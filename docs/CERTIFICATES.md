# Certificate formats and replay guide

Return to the [README](../README.md) for installation, the paper-to-code index and the full build. All commands on this page assume the repository root as the working directory. The directory names PNP208 through PNP212 follow the research notes. The paper numbers its sections independently.

## Reproduce one part

First run `python3 -B verify.py integrity` to verify the archived bytes. Each row below then works independently with the indicated tools. Running a package directly bypasses the top-level hash check.

| Command | Question | Tools beyond Python 3.10+ |
|---|---|---|
| `python3 -B tools/cnf.py` | Are both CNFs unsatisfiable, and does each private model work? | None |
| `sh artifacts/PNP208/verify.sh` | Do the small bases, traces, encodings, detector witnesses and transfer examples check? | POSIX shell, C++17 |
| `sh artifacts/PNP209/verify.sh` | Do the shifted instance, core, weighted signatures and balance witnesses check? | POSIX shell, C++17 |
| `sh artifacts/PNP209b/run.sh` | Do the five-level upper traces and the local degree-six separation check? | POSIX shell |
| `python3 -B artifacts/PNP210/verify.py fast` | Do the three finite premises pass direct C++ replay? | C++17 |
| `python3 -B artifacts/PNP210/verify.py numbers` | Do the additional compiled Lean checkers pass and reject corrupted inputs? | C++17, Lean 4.36.0, leanc |
| `python3 -B artifacts/PNP211/verify.py numbers` | Can the reflection list, static ranks and local closure be recomputed? | None |
| `python3 -B artifacts/PNP212/verify.py numbers` | Does the six-level evidence pass without repeating the sparse solve? | C++17 |
| `python3 -B artifacts/PNP212-prior-check.py` | Do 128 supplementary one-step checks over the field pass? | None |
| `python3 -B verify.py solve` | Can the entire sparse table be regenerated from the window table? | C++17 |

The combined [runner](../verify.py) also invokes unit tests and an independent bitset census. The [audit directory](../audit) stores historical transcripts. [PNP212/logs](../artifacts/PNP212/logs) contains the five expected transcripts used in direct comparisons. The scripts treat a failed assertion, comparison or subprocess as a failure. Keep Python assertions enabled throughout.

## The three finite premises

[Theorem 4](../Mycielski-PC3-en.pdf) combines finite computations with transfer statements. The three main inputs live in [PNP210/evidence](../artifacts/PNP210/evidence). The [C++ and Lean implementations](../artifacts/PNP210/check) use field elements $0,1,-1$ with $-1=2$ in $\mathbb F_3$. Read all multi-byte binary integers as little-endian. The C++ readers are the reference for column order and the exact binary layout.

### GM(9,4) at degree five

[gm94.basis](../artifacts/PNP210/evidence/gm94.basis) represents rows in the uncentred 37-variable system. Each row starts with a 32-bit unsigned term count. Each 32-bit unsigned term encodes twice the column ID plus a sign bit. Bit zero clear means $+1$ and bit zero set means $-1$. Within a row the IDs decrease strictly. See `columns` in [verify94.cpp](../artifacts/PNP210/check/verify94.cpp) for the enumeration of the 850,668 columns.

Check that the monic rows have distinct, increasing leaders and that the constant is never a pivot. The pivot counts from degree zero through five are `0, 0, 72, 2593, 45532, 522073`. The verifier tests membership of all 37 field and 72 edge equations, then all 1,783,289 admissible products by single variables. Closure under the permitted operations keeps the derivation space inside the certified span. [Prior210.lean](../artifacts/PNP210/check/Prior210.lean) checks the supplied reductions independently. The earlier PNP208 and PNP209 runners read this same basis.

### GM(9,5) at degree six

[steps9.txt](../artifacts/PNP210/evidence/steps9.txt) is an apex-centred derivation. A line contains a sign, an axiom index (zero for none), a block count, then that many pairs of signed earlier row IDs and monomial codes. Each nonzero base-64 digit of a multiplier is a variable index. Apply the leading sign to the assembled row. The degree test includes intermediate multiplications. [check_trace.cpp](../artifacts/PNP210/check/check_trace.cpp) and [Short210.lean](../artifacts/PNP210/check/Short210.lean) check 3,607 rows containing 276,094 blocks, with maximum degree six and final row 1.

### GM(11,5) at degree six

[gb11_7.bin](../artifacts/PNP210/evidence/gb11_7.bin) certifies the **degree-six exclusion**. The historical filename reflects the proposed next degree. [verify11.cpp](../artifacts/PNP210/check/verify11.cpp) checks input membership and scans 37,484,811 unordered pairs among 8,659 monic rules. All 112,047 pairs with least common multiple of degree at most six reduce to zero. [Replay210.lean](../artifacts/PNP210/check/Replay210.lean) checks the reduction data generated during replay.

The additional [gm115.json](../artifacts/PNP210/evidence/gm115.json) gives a degree-seven derivation in uncentred variables. It contains the width, a list of elementary instructions and the final row index. [Addendum210.lean](../artifacts/PNP210/check/Addendum210.lean) and [check.py](../artifacts/PNP209b/check.py) verify the 4,287-row witness. The [local6.json](../artifacts/PNP209b/local6.json) test separately checks a seven-axiom local system with 366 pivots and 780 products. Its scope is that local system.

The runner writes reduction hints to temporary files. It also tries a malformed multiplier, a nonedge, a truncated rule, a changed reduction step and a changed degree-five hint. Each must fail for the expected reason. The four Lean programs execute arithmetic checks on files. See the [README](../README.md) for the separate Lean proof build.

## The 79-vertex case

### Rule files and independent counts

Both [deg6.bin](../artifacts/PNP212/checks/deg6.bin) and the preceding `gb11_7.bin` are streams of sparse rows with a 32-bit unsigned length followed by that many 64-bit unsigned terms. In a term $q$, the low bit is the sign as above. Read the remaining bits as base 128 for the 78-variable system or base 64 for the 55-variable system. Read digits starting at the least significant end. They are nondecreasing, one-based variable IDs. The empty monomial has code zero. The basis in `gm94.basis` uses a different, column-based encoding.

[filter.cpp](../artifacts/PNP212/checks/filter.cpp) checks 78 field, 13 apex and 143 other edge equations. It processes 13,243 rules, examines 87,681,903 pairs, reduces 201,588 eligible overlaps and checks the degree filtration. The audited ranks at degrees one through six are `0, 156, 230, 427, 1975, 10455`. See [filter.log](../artifacts/PNP212/logs/filter.log).

[dimension.cpp](../artifacts/PNP212/checks/dimension.cpp) uses a trie. [census.cpp](../tools/census.cpp) enumerates multiples of the leading monomials using a bitset. The second implementation can be run on its own.

```sh
work=$(mktemp -d)
c++ -O3 -std=c++17 tools/census.cpp -o "$work/census"
"$work/census" artifacts/PNP212/checks/deg6.bin > "$work/counts"
diff -u audit/census.log "$work/counts"
```

For the centred standard counts $a_d$ take $a_d=0$ for negative $d$. Restoring the apex contributes $a_d+a_{d-1}+a_{d-2}$ new dimensions at degree $d$. Sum these contributions through the desired order.

| Degree | Centred standard monomials | New dimensions with apex | Cumulative with apex |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 78 | 79 | 80 |
| 2 | 2,925 | 3,004 | 3,084 |
| 3 | 70,148 | 73,151 | 76,235 |
| 4 | 1,207,141 | 1,280,214 | 1,356,449 |
| 5 | 15,850,965 | 17,128,254 | 18,484,703 |
| 6 | 164,855,327 | 181,913,433 | 200,398,136 |

The extra row at degree seven in [dimension.log](../artifacts/PNP212/logs/dimension.log) only counts avoidance of leaders known through degree six. Degree-seven overlaps may produce further relations. **Do not use that row as a degree-seven quotient dimension.**

### Reconstruct a moment

1. [glue.py](../artifacts/PNP212/checks/glue.py) recomputes the sign moments. [tables.py](../artifacts/PNP212/checks/tables.py) regenerates [table.txt](../artifacts/PNP212/checks/table.txt). The 18,564 entries represent the folded seven-column windows.
2. [windows.cpp](../artifacts/PNP212/checks/windows.cpp) uses those windows as boundary data. The `solve` mode recomputes 10,217,538 rows, 5,532,871 pivots and 2,111,051 nonzero entries outside the windows. It compares the output byte for byte with [six.txt](../artifacts/PNP212/checks/six.txt).
3. [check_moments.cpp](../artifacts/PNP212/checks/check_moments.cpp) reads the tables directly. It checks 10,494,360 rows using 33,232,140 monomial evaluations across six edge orbits, without relying on the solver's pivot choices. All residuals must vanish.
4. [check_targets.py](../artifacts/PNP212/checks/check_targets.py) expands each of 572 products in vertex coordinates. The convention is $z_i=X_{i+1}-X_i$. Each evaluation must equal 1. This step can be run on its own with the Python standard library.

Both text files store decimal key and value pairs, one per line. For zero-based column $c$ and level $j$, use digit $1+6c+j$. Pack sorted digits into a base-128 integer with the smallest digit least significant. Reduce exponents by the field equations and the top-level square equation. If the support fits inside a window, use relative column parity to fold into two columns. Otherwise choose the minimum code under rotations and reflection. Missing outside keys have value zero. [readWord](../artifacts/PNP212/checks/check_moments.cpp) implements this lookup.

### Local calculations and the open case

[orbits.json](../artifacts/PNP211/checks/orbits.json) records the symmetry calculation for the 572 products, yielding 286 reflection representatives. [representatives.json](../artifacts/PNP211/checks/representatives.json) and [loc7.json](../artifacts/PNP211/checks/loc7.json) record separate calculations in local sign systems. In particular, a residual rank of 571 in a local calculation is compatible with the reflection count of 286. These are different operations. Extending the functional to order seven on the whole graph remains open.

## Appendix A and earlier examples

[shift9.cnf](../artifacts/PNP209/data/shift9.cnf) and [core.cnf](../artifacts/PNP209/data/core.cnf) are DIMACS files on 230 variables with 771 and 214 clauses respectively. [cnf.py](../tools/cnf.py) checks strict submultiset inclusion and uses direct DPLL search on each file without assuming any graph interpretation. Each line of [private214.tsv](../artifacts/PNP209/data/private214.tsv) contains a one-based clause ID and a 230-bit assignment. That assignment violates exactly the specified core clause. Together with unsatisfiability this proves inclusion-minimality of the core. It does not establish that 214 is the smallest possible size of an unsatisfiable subset.

[verify.py in PNP209](../artifacts/PNP209/tests/verify.py) independently checks the reconstruction, the 126 square conditions, the corresponding Lean input and the weighted calculation. [balance.tsv](../artifacts/PNP209/data/balance.tsv) has 30 strings of length 33 and unit weights. Swap labels 1 and 2 to obtain another 30 rows. Each vertex has counts 20/20/20. The distributions of the entire 1-set and 2-set agree. The number of simultaneous zeros at the endpoints is two for 70 edges and zero for 12 edges. The maximum frequency is $2/60=1/30$. The matching lower bound uses the separate [weighted argument](../Lean/Lower209.lean).

The [PNP208 evidence](../artifacts/PNP208/evidence) includes earlier small graph encodings, a degree-five trace, a basis for GM(7,3) and the 111-clause core of a [different example](../artifacts/PNP208/proof/ColorPair207.cnf). Its scripts also compare the [archived task statements](../artifacts/PNP208/sources) with the corresponding Lean declarations. These reference inputs are retained so the comparison works offline.

## Optional searches

The standard replay checks the archived witnesses without asking an optimization or discovery program to rediscover them. The following are additional experiments. Run searches in a scratch directory or a disposable clone because some programs write fixed filenames.

- `python3 -B artifacts/PNP210/verify.py generate` compiles [trace.cpp](../artifacts/PNP210/search/trace.cpp) and [fast.cpp](../artifacts/PNP210/search/fast.cpp) in temporary storage and requests byte-for-byte comparisons against the archived width-nine trace and width-eleven rules.
- [seek.cpp](../artifacts/PNP212/checks/seek.cpp) is a search program. Use `-DD=6` when studying the archived degree-six computation. The source defaults to degree seven. The latter search is outside the reproduction procedure and can require substantially more resources.
- For the earlier CNF stress tests, [check_cnf.py](../artifacts/PNP208/tests/check_cnf.py) additionally needs the `python-sat` package with CaDiCaL 1.9.5 support. Run `python3 -B artifacts/PNP208/tests/check_cnf.py` in an environment with that optional dependency. The main DPLL checker is self-contained.

When comparing independent implementations, report the first difference in a row, pivot, overlap, residual or target value. Equal output bytes are useful for the deterministic reruns here. Different valid derivations or pivot choices can still certify the same claim.
