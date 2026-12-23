# Lower bounds for the path sum over causal sets

**Arhan Canli** (Quantavane). Preprint, December 2026, version 1.4: [`paper/main.pdf`](paper/main.pdf). Main theorem proved in Lean 4. Not peer reviewed.

In causal set theory spacetime is a finite partial order, and quantum gravity is a sum Z(b) over all of them, weighted by exp(i b S) with the Benincasa-Dowker-Glaser action S. Here S is scaled so that b is the phase per link.
How large is the whole sum?

**Scope first.** In four dimensions b = (4/√6)(ℓ/ℓ_p)², where ℓ is the discreteness length. For more than half of the couplings 0 < b ≤ 0.02 (ℓ ≤ 0.11 ℓ_p) the sum is at least 2^(εn²) with a small fixed ε > 0. No single coupling b that is not a multiple of 2π is settled. For the plain action with
ℓ ≥ ℓ_p nothing is claimed, except near the points b = 2πk, where the phases repeat. It does not conflict with the suppression of layered causal sets found by Carlip, Carlip and Surya: their condition first holds at ℓ = 1.136 ℓ_p and fails near b = 2πk.
For the smeared action with nonlocality scale ξ = 2ℓ the range goes up to a few ℓ_p.

**Theorem.** For every φ > 0, 0 < η < 1/4 and every large n, |Z(b)| ≥ 2^((1/4-η)n²) for all b in [-φ, φ] outside a set of relative measure at most a φ/η + o(1). The constant is a = 5.39 for d = 4, and a = 0.284 for d = 2, for the link
action, and for the smeared action in d = 4 with ξ ≥ 1.69 ℓ. The set may depend on n.

**What follows.** For such b no class of 2^(o(n²)) causal sets, for example all sprinklings into Minkowski space of a fixed dimension, can dominate the sum. We do not say which causal sets do.

**Also proved**
- In d = 2, in d = 4 and for the link action Z has period 2π in b. For every large n the sum is exponentially large in n² on at least 27 per cent of the circle of phases for the link action and for d = 2, and on at least 1.4 per cent for d = 4.
- Link action, weak coupling: log₂|Z|/n² = 1/4 - b²/(32 ln 2) + o(φ²) in the mean over |b| ≤ φ.
- Link action, b = π: an upper bound with an explicit constant, exact values up to n = 12, and lower bounds for the sums over orders with a fixed number of maximal elements.

**Earlier work.** Loomis and Carlip (1709.00064) computed the sum over two-layer orders to leading order; it is large at weak coupling and small in a window of larger couplings that begins at ℓ = 1.136 ℓ_p for d = 4 (value corrected in 2311.18238). Mathur, Singh and Surya (2009.07623) showed that the link action suppresses the typical three-layer orders in the same range, and found a class of orders that no coupling suppresses.
Carlip, Carlip and Surya (2209.00327, 2311.18238) treated typical layered orders with the full action.
Four preprints on Zenodo, all older than the first version of this paper, study exact sums over classes of layered orders; none treats the sum over all orders. S. Kaneko ([7 October 2026](https://doi.org/10.5281/zenodo.23128024)) finds a class of three-layer orders whose sum with the link action grows like exp(0.049 n²) at a coupling where the leading-order estimates predict suppression. An anonymous preprint ([2 December 2026](https://doi.org/10.5281/zenodo.24751936)) shows for two-layer orders that the exact sums do not follow the leading-order estimate; with each isomorphism class counted once, the sum is exponentially large in n² at phase π per link, and for infinitely many n on a set of couplings of positive measure in the window where suppression was predicted. D. Rozhkov ([6 December 2026](https://doi.org/10.5281/zenodo.24890587)) and D. V. Vi ([14 December 2026](https://doi.org/10.5281/zenodo.25191827)) study three-layer orders with the full action in d = 4. The proof in the anonymous preprint has the same pattern as ours and is earlier: a sum that is large at one point cannot be small at most couplings nearby. We found these works on 23 December 2026, after version 1.3 was public.
We found no earlier lower bound for the sum over all orders. If you know one, please open an issue and it will be credited.

**Version 1.4** adds this credit. The theorems, the proofs, the Lean files and the programs are unchanged.
The upper bound for the full sum is in [quantavane-causal-set-sum](https://github.com/arhancanli/quantavane-causal-set-sum).

## The idea
At imaginary b the sum has only positive terms, and the orders of height 2 alone make it at least 2^(n²/4) in size near b = 0. The logarithm of the modulus of an analytic function is subharmonic, so its value at a point is at most an average of its
values on the real line. A sum that is large at imaginary b therefore cannot be small for most small real b. The proof takes half a page.

## The main theorem is checked by Lean
The theorem above, for the link action, d = 2 and d = 4, and its consequence for small classes are proved in Lean 4 with Mathlib, with nothing assumed and only the three standard axioms.

| Statement | Lean name |
|---|---|
| the inequality behind the theorem, for labelled and naturally labelled orders; for isomorphism classes | `QGCLow.main_ineq`; `QGCLow.main_ineq_w` |
| the theorem for general actions; labelled orders, natural labels, isomorphism classes | `QGCLow.weak_coupling` |
| the constants 0.284, 0.284 and 5.39 | `QGCLow.link_action`, `QGCLow.two_dim`, `QGCLow.four_dim` |
| no class of 2^(o(n²)) orders dominates | `QGCLow.small_classes` |

[The workflow "Lean proof"](https://github.com/arhancanli/quantavane-causal-set-lower-bound/actions/workflows/lean.yml) builds everything from the sources on a GitHub machine and replays it through Lean's kernel. Not in Lean: the smeared action, the count for Minkowski space, the circle of phases, and the finer results for the link action. What Lean cannot check is whether the definitions say what they should: see `link_action` in `lean/QGCLowRange.lean`, which is written out in full, and `Z`, `F`, `kap` in `lean/QGCLowSum.lean`.

## Programs
`programs/` contains tests of the statements on small cases, in Python and C; see `programs/README.txt`. The proofs do not depend on them.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
