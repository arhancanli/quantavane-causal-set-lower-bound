# Theorem 1 and Sections 1, 2 of the paper on small cases (needs numpy).
# Input: actions_table.txt, made by enumerate_actions for n = 1..7 (columns n, action, ensemble, value of S, count).
# action 0: links; 1: (1,-2,1); 2: (1,-9,16,-8).  ensemble 0: labelled, 1: natural labels, 2: isomorphism classes times n! (n <= 6).
import math, sys
import numpy as np
L2 = math.log(2); pi = math.pi; bad = 0
def report(name, ok, val=''):
    global bad
    bad += (not ok); print('ok  ' if ok else 'BAD ', name, val)
H = {}
for l in open('actions_table.txt'):
    n, k, e, s, c = map(int, l.split()); H.setdefault((n, k, e), []).append((s, c))
lab = {n: sum(c for s, c in H[n, 0, 0]) for n in range(1, 8)}
report('numbers of labelled orders', [lab[n] for n in range(1, 8)] == [1, 3, 19, 219, 4231, 130023, 6129859])
def F(n, k, e, b):
    h = H[n, k, e]; s = np.array([x[0] for x in h], float); c = np.array([x[1] for x in h], float)
    if e == 2: c = c / math.factorial(n)
    return np.log2(np.abs(np.exp(1j * np.outer(b, s)) @ c) + 1e-300) / n**2
def E(n, k):
    s = [x[0] for x in H[n, k, 0]]; return min(max(-min(s), 0), max(s) - n * n // 4) / n**2
print('E_n for n = 2..7:', {a: [round(E(n, k), 4) for n in range(2, 8)] for k, a in enumerate(('links', 'd=2', 'd=4'))})
report('E_n = 0 for the link action', all(E(n, 0) == 0 for n in range(2, 8)))
M = 1 << 15; x = (np.arange(M) + .5) / M * pi        # Z has period 2 pi and |Z| is even
worst = [9, 9]; cases = 0
for (n, k, e) in H:
    if n < 2: continue
    kap = math.log2(lab[n]) / n**2; kp = kap - .25 + 1 / (4 * n * n) + (math.log2(math.factorial(n)) / n**2 if e == 2 else 0)
    f = np.concatenate([F(n, k, e, x[i:i + 4096]) for i in range(0, M, 4096)])
    for y in (.02, .05, .1, .3, 1, 3):               # inequality (1); the kernel is summed over the periods
        ker = np.sinh(y) / (np.cosh(y) - np.cos(x)); left = float(np.mean(ker * (kap - f)))
        worst[0] = min(worst[0], kp + (1 / 8 + E(n, k)) * y / L2 - left); cases += 1
    for ph in (.01, .1, .5, 1, 3):                   # part (a)
        b = (np.arange(4000) + .5) / 4000 * ph
        worst[1] = min(worst[1], pi * (kp + (1 / 8 + E(n, k)) * ph / L2) - float(np.mean(kap - F(n, k, e, b))))
report('inequality (1), %d cases, smallest right side minus left side' % cases, worst[0] > -1e-4, '%.5f' % worst[0])
report('Theorem 1(a), smallest right side minus left side', worst[1] > 0, '%.5f' % worst[1])
# constants
a = lambda C: pi * C / (2 * L2)
report('constants 0.284 and 5.39', a(1 / 8) < .284 and a(19 / 8) < 5.39, (round(a(1 / 8), 5), round(a(19 / 8), 4)))
u = 4 / math.sqrt(6)
report('d=4: more than half for l <= 0.118, 90 per cent for l <= 0.053', 4 * a(19 / 8) * .023 < .5 and u * .118**2 <= .023 and 4 * a(19 / 8) * .0046 < .1 and u * .053**2 <= .0046)
report('smeared, xi = 2l: 97 per cent for l <= 1, more than half for l <= 4', 4 * a(1 / 8) * u / 64 < .03 and 4 * a(1 / 8) * u / 64 * 16 < .5, round(u / 64, 5))
t = math.sqrt(27 / 4 * math.exp(-.5) - 1); b0 = 2 * math.atan(t)
report('window of condition (5) of Carlip-Carlip-Surya', abs(b0 - 2.108) < 1e-3, 'b0 %.4f, l from %.4f to %.4f; b = 2 pi at l = %.4f' % (b0, math.sqrt(b0 / u), math.sqrt((2 * pi - b0) / u), math.sqrt(2 * pi / u)))
def frac(E):
    best = (0, 0)
    for i in range(1, 400000):
        r = 1 - i / 400000 * .5; g = math.log2(1 + r) + 4 * E * math.log2(r)
        if g <= 0: break
        best = max(best, (4 * math.atan((1 - r) / (1 + r) * math.tan(pi / 2 * g)), r))
    return best
A, B = frac(0), frac(9 / 4)
report('parts of the circle', A[0] > 1.71 and B[0] > .092 and B[0] / 2 / pi > .014 and A[0] / 2 / pi > .27, '%.4f (r=%.3f) and %.5f (r=%.5f)' % (A + B))
# f(j,eps) <= 1 for eps <= 1/8
def f4(j, e):
    p = [math.comb(j, i) * e**i * (1 - e)**(j - i) if i <= j else 0 for i in range(4)]; return p[0] - 9 * p[1] + 16 * p[2] - 8 * p[3]
m = max(f4(j, i / 1600) for i in range(1, 201) for j in range(1, 400))
report('f(j,eps) <= 1 for eps <= 1/8', m <= 1, 'largest value for j >= 1: %.4f; at eps = 0.6, j = 2: %.2f' % (m, f4(2, .6)))
print('ALL CHECKS PASSED' if not bad else 'FAILED: %d' % bad)
