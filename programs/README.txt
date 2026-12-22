Programs for "Lower bounds for the path sum over causal sets" (Arhan Canli, Quantavane)
https://github.com/arhancanli/quantavane-causal-set-lower-bound

Python 3 and a C compiler. numpy is needed for check_theorem1.py and analyse_values.py. Run everything inside this folder.
Build a C program with:  cc -O2 -o NAME NAME.c -lm
Times are for one core of a laptop. The programs test finitely many cases; the proofs are in the paper.

THEOREM 1 AND THE CIRCLE OF PHASES (Sections 1 and 2)
1. python3 check_theorem1.py                    3 seconds
   Inequality (1) and part (a) for all orders with n = 2..7, three actions, three kinds of orders; the numbers E_n; all constants.
   Last line: ALL CHECKS PASSED
   Its input actions_table.txt is made by:  for n in 1 2 3 4 5 6 7; do ./enumerate_actions $n; done > actions_table.txt
   Last line on the screen: n=7 max(-S)= 0 12 75 max(N0+..+N3)=19
   enumerate_actions_second.c is a second program for the same table, by another method (transitive triangular matrices): cc -O2 -o enumerate_actions_second enumerate_actions_second.c -lm

THE CUBES (Section 5)
2. python3 check_cubes_small.py                 4 seconds
   All orders with n <= 5; also the formula for exactly k maximal elements and the bounds for antichain polynomials.
   Last line: antichain polynomial bounds: largest ratio, theta = 180 degrees 1.000000, theta = 65 degrees 1.000000 (must be <=1)
3. python3 check_cubes_layered.py               7 seconds
   Layered diagrams with defects, n = 9.  First line: all rules : violations 0 of 6000 ...
   With one of the rules left out there are violations, as there should be. Then a comparison with the three-layer sum.
4. ./check_cubes_second 0 ; ./check_cubes_second 1 2 ; ./check_cubes_second 2 ; ./check_cubes_second 3      1, 6, 1, 14 seconds
   A second program for the same: all orders with n <= 6, random diagrams with up to 26 elements. VIOL=0 for drop=0.
   The lines "control large" leave out one rule each and end with VIOL=19940, 103, 30, 1156, 1991.  Last line: RESULT done

EXACT VALUES (Section 10)
5. ./enumerate_orders 9 links_table.txt         1 minute, less than 100 MB
   Last line: Z_12(-1)=-188370947821
   links_table.txt: n, number of maximal elements, number of links, number of labelled orders.
6. ./check_values_direct                        21 seconds
   A second program: lists all sets of links for n <= 7.  Last line: RESULT mismatches with the formula for Z_{n,k}, for n<=7: 0
7. python3 compare_values.py                    1 second
   The same values from links_table.txt.  Last line: 11 1396281677105899 3263709967 119487545086687683181 1794573628863833731
8. python3 analyse_values.py                    2 seconds
   Zeros of the polynomials, sizes on the circle, the parts with k maximal elements (floating point; observations only).

NUMBER OF MAXIMAL ELEMENTS AND CONSTANTS (Sections 6 to 9)
9. ./check_antichain_polynomials                1 second
   All graphs with at most 6 vertices, 12000 random ones with 7 to 11.  Last lines: bad=0 (twice), RESULT done
10. ./check_maximal_elements                    1 second
   Ratio of the exact sum to its main term.  Line before the last: ... k=80:1.000000 k=500:1.000000 k=2110:1.000000
11. python3 check_constants.py                  1 second
   Every numerical constant in the proofs of Sections 6 to 9.  50 lines, all beginning with ok
