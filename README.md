# Polynomial Calculus Degree Bounds for Generalized Mycielski Graphs over 𝔽₃

**JA-Royce** · Research preprint · 15 December 2026 · Manuscript 0.1.0-rc.1

[Read the paper](Mycielski-PC3-en.pdf) · [Main Lean statements](Lean/MainTheorems.lean) · [Certificate formats and replay guide](docs/CERTIFICATES.md) · [Checksums](SHA256SUMS)

How does the height of a generalized Mycielski graph affect the minimum degree of a three-colouring refutation? For odd base cycles we prove a uniform upper bound of $r+2$ for graphs with $r$ levels. At five levels the exact degree changes from six at nine columns to seven at every odd width of at least eleven. The six-level graph with thirteen columns still has two possible answers, seven and eight.

This repository contains the English preprint, Lean 4 proofs, computational witnesses, checker source code, optional search programs and reference outputs. **A good first experiment is `python3 -B verify.py quick`.** It uses only the Python standard library and checks both the CNF example in Appendix A and the 572 target evaluations in §11.

## 1. Get a reproducible copy

```sh
git clone https://github.com/JA-Royce/mycielski-pc3.git
cd mycielski-pc3
git rev-parse HEAD
python3 -B verify.py quick
```

Record the commit printed by Git when reporting results. You can also [download the repository ZIP](https://github.com/JA-Royce/mycielski-pc3/archive/refs/heads/main.zip) and work in the extracted directory. All numerical inputs are ordinary repository files. No Git LFS, SAT solver, commercial software or external dataset is required for the standard checks.

Every mode first checks [SHA256SUMS](SHA256SUMS), compares the two generated Lean files with the module sources, and inspects the **stored** Lean audit reports. These steps detect changed files and stale build inputs. To recheck the proofs themselves use §3 below.

Look for these lines in the quick run, interspersed with other output.

```text
UNSAT 214 clauses, 2755 search nodes
UNSAT 771 clauses, 7135 search nodes
PASS strict submultiset, 214 single-deletion models, 3 SAT controls
OK 572 vertex-coordinate products, each evaluated at 1. Convention z_i = X_next - X_current.
PASS release check quick
```

## 2. Choose how much to verify

Run from the repository root with **Python 3.10+**, assertions enabled. Each command stops on a failed check. The final line of a successful run is `PASS release check <mode>`.

| Command | What runs | Additional requirements |
|---|---|---|
| `python3 -B verify.py integrity` | SHA-256, source consistency, archived axiom queries and shared input equality | None |
| `python3 -B verify.py quick` | Integrity, regression tests, statement matching, signed clauses, deletion models, balanced rows, direct DPLL and target evaluations | None |
| `python3 -B verify.py certificates` | Quick plus all six numerical packages, including the C++ reductions, direct moment evaluation, both dimension algorithms and the supplementary rank checks | POSIX shell, C++17 |
| `python3 -B verify.py numbers` | Certificates plus four compiled Lean programs replaying the small-graph evidence and five rejection tests | As above, plus Lean 4.36.0 and `leanc` |
| `python3 -B verify.py solve` | Reconstruct the sparse solution from the archived window table, compare the solver transcript and require byte equality with `six.txt` | C++17 |
| `python3 -B verify.py lean` | Rebuild both proof batches from source in an empty temporary directory and audit their axiom output | Git, Lean 4.36.0, prepared mathlib packages |
| `python3 -B verify.py all` | Numbers, solve and the clean Lean rebuild in sequence | All of the above |

**Numerical environment.** Use a 64-bit little-endian host such as arm64 macOS or x86-64 Linux. The C++ sources use GCC/Clang extensions including `unsigned __int128` and `__builtin_clzll`. Keep `c++` on PATH even if you set `CXX`. The Python entry points require no pip packages. Some optional discovery and third-party SAT experiments are documented [separately](docs/CERTIFICATES.md#optional-searches).

**Resources.** The degree-six filter alone indexes 406,481,544 monomials and allocates one signed byte per column before its auxiliary tables. Allow several GB of free memory and temporary space. The proof toolchain and mathlib cache use additional disk space. Run large checks sequentially on memory-constrained machines. Solver and reduction runs may be quiet while a subprocess is working.

## 3. Rebuild the Lean proofs

Install [elan](https://github.com/leanprover/elan) or an equivalent Lean distribution. The [toolchain](lean-toolchain) pins Lean 4.36.0. The [Lake manifest](lake-manifest.json) pins mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and eight other dependencies. On a fresh machine the first build needs network access.

```sh
lean --version
sh tools/deps.sh
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env leanchecker -v VerifySTD
LEAN_NUM_THREADS=1 lake env leanchecker -v VerifyPC
python3 -B verify.py all
```

The default Lake target builds [VerifySTD](Batches/VerifySTD.lean) and [VerifyPC](Batches/VerifyPC.lean). The two `leanchecker` commands replay the compiled project declarations starting from their imports. Use separate processes. A combined invocation crashed on the original arm64 build machine, while each separate invocation succeeded. The additional `all` command independently elaborates the project sources in a temporary directory. It also runs the numerical checks, so you can skip the individual modes in §2.

- [Lean/](Lean) contains 50 source modules. [tools/batches.py](tools/batches.py) checks that the default compilation units contain the same bodies in dependency order. It moves the Std-only queries from `Audit209` to the Std batch.
- [tools/rebuild.py](tools/rebuild.py) checks the dependency Git revisions and uses only external package directories on its Lean search path. To reuse an existing package cache run `python3 -B verify.py lean --packages /path/to/.lake/packages`. The imported dependency binaries remain trusted.
- For per-file import checks use `lake build Mycielski` separately. This optional layout costs more memory and time. The recorded successful builds used the two batches. Avoid importing both layouts into one Lean session.
- The [PC audit](audit/pc.log) and [Std audit](audit/std.log) record 141 and 29 axiom queries covering 153 distinct declarations. Four report no axioms. The others use subsets of `propext`, `Classical.choice` and `Quot.sound`. These figures count selected queries and declarations.

## 4. Locate a claim in the paper

The graph $\mathrm{GM}(k,r)$ has $kr+1$ vertices. The $r$ levels include the base cycle and exclude the apex. In the table $k$ is odd and at least three. Each vertex has one variable over $\mathbb F_3$. The inputs are $X_v^3-X_v$ and $(X_u-X_v)^2-1$ for edges $uv$. $D(k,r)$ is the least degree at which the constant 1 is derivable. The degree bound applies before reducing by the inputs, including immediately after a multiplication.

| Paper | Result | Where to verify |
|---|---|---|
| Sections 3–5 · Theorem 1 | $D(k,r)\le r+2$ for $r\ge1$ | [Upper211](Lean/Upper211.lean), `Sect211.condition` and `Sect211.allLayers` |
| §6 · Theorem 2 | Equivalent paired-product test at degree $r+1$ for $r\ge2$ | [Results212](Lean/Results212.lean) and [Next212](Lean/Next212.lean), `allTargets`, `gapUnique` and `nextGap` |
| §7 · Proposition 3 | $D(k,2)=4$ for $k\ge5$ and $D(k,3)=5$ for $k\ge7$ | [PC208](Lean/PC208.lean), [Quartic208](Lean/Quartic208.lean), [Winding208](Lean/Winding208.lean) and Theorem 1 |
| §8 · Theorem 4 | $D(k,4)=6$ for $k\ge9$. At five levels $D(9,5)=6$ and $D(k,5)=7$ for $k\ge11$ | [Transfer209](Lean/Transfer209.lean), [Transfer210](Lean/Transfer210.lean), [Lift210](Lean/Lift210.lean) and [three finite premises](docs/CERTIFICATES.md#the-three-finite-premises) |
| Sections 9–10 · Theorem 5 and Corollary 6 | $7\le D(13,6)\le8$, filtered spaces and extension count | [Steps212](Lean/Steps212.lean), [rule filter](artifacts/PNP212/checks/filter.cpp), [trie count](artifacts/PNP212/checks/dimension.cpp) and [bitset count](tools/census.cpp) |
| §11 · Proposition 7 | One normalized order-six functional evaluates all 572 specified products to 1 | [Direct moment checks](artifacts/PNP212/checks/check_moments.cpp) and [target expansions](artifacts/PNP212/checks/check_targets.py) |
| §12 | Extension criteria and a reduction to 286 reflection representatives | [Moments209](Lean/Moments209.lean), [Parity212](Lean/Parity212.lean), [orbits](artifacts/PNP211/checks/orbits.py) and [supplementary checks](artifacts/PNP212-prior-check.py) |
| Sections 13–14 · Proposition 8 | An extension obstruction for an augmented cycle, with ordinary cycles treated separately | [Results212](Lean/Results212.lean), `augmentedJump` and [Cycle211](Lean/Cycle211.lean), `Ring211.everyOrder` |
| Appendix A | A 771-clause obstruction, an inclusion-minimal 214-clause subformula and the balanced-table optimum $1/30$ | [Raw209](Lean/Raw209.lean), [Lower209](Lean/Lower209.lean), [Upper209](Lean/Upper209.lean), [witness checks](artifacts/PNP209/tests/verify.py) and [independent SAT search](tools/cnf.py) |

## 5. Interpret the numerical evidence

For the cleanest way to inspect the lower bounds, start with [the three finite premises](docs/CERTIFICATES.md#the-three-finite-premises). The Python runners compile the checkers from source. The searches that proposed the bases need not be rerun.

| Input | Expected observation |
|---|---|
| [GM(9,4)](artifacts/PNP210/evidence/gm94.basis) | 109 inputs and 1,783,289 legal variable products reduce into a space without a constant pivot |
| [GM(9,5)](artifacts/PNP210/evidence/steps9.txt) | 3,607 rows, 276,094 blocks, maximum degree six, final constant 1 |
| [GM(11,5)](artifacts/PNP210/evidence/gb11_7.bin) | 8,659 rules, 37,484,811 pairs examined, 112,047 eligible overlaps reduced to zero |
| [GM(13,6)](artifacts/PNP212/checks/deg6.bin) | 13,243 rules, 87,681,903 pairs examined, 201,588 eligible overlaps reduced to zero and full ranks through degree six |
| [Window table](artifacts/PNP212/checks/table.txt) and [sparse solution](artifacts/PNP212/checks/six.txt) | 18,564 window entries and 2,111,051 nonzero outside entries. All 10,494,360 multiplier checks give zero residuals. |

A moment here is a linear functional annihilating the bounded derivation space. Positivity is not assumed. For the 79-vertex graph, the quotient dimensions with the apex restored are 18,484,703 at order five and 200,398,136 at order six. The filtration argument in Sections 9–10 makes restriction surjective. The dimension difference gives **$3^{181913433}$ extensions of each prescribed fifth-order moment**.

**Scope of verification.** Lean checks the statements in its source files with their explicit hypotheses. For example, [`MycielskiPaper.sixRange`](Lean/MainTheorems.lean) takes the degree-six exclusion as a hypothesis. C++, Python and compiled Lean programs check finite objects. The correspondence between their file formats and the hypotheses, the apex restoration argument and parts of the dimension proof are written out in the paper. The project does not contain a kernel proof that parses every large certificate.

The 572 evaluations concern degree six. The 286 representatives are inputs to the unresolved degree-seven test. The data do not decide whether the answer is seven or eight, or establish unbounded degree on the diagonal family. No conclusion about P versus NP follows.

## 6. Report a reproduction or a discrepancy

Please include the commit SHA, operating system and architecture, `python3 --version`, `c++ --version`, `lean --version` when relevant, the exact command, its exit status and the first differing count or error. [Reference logs](audit) are included for comparison. Remove personal paths from logs before posting to [Issues](https://github.com/JA-Royce/mycielski-pc3/issues).

If a hash fails, compare a fresh checkout of the same commit before investigating numerical differences. A manifest identifies the expected bytes relative to a trusted revision. A downloaded checksum alone does not establish provenance. Run checks in an unmodified copy and use a separate directory for experiments.

## Citation and attribution

```bibtex
@misc{JARoyceMycielskiPC32026,
  author = {{JA-Royce}},
  title  = {Polynomial Calculus Degree Bounds for Generalized {Mycielski} Graphs over {$\mathbf{F}_3$}},
  year   = {2026},
  note   = {Research preprint, version 0.1.0-rc.1},
  url    = {https://github.com/JA-Royce/mycielski-pc3}
}
```

Cite the Git commit alongside the preprint for a specific computational result. The graph encoding and derivation rules come from [OpenGoat at revision 4db4bf95](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Defs/ProofComplexityPC3.lean). The [upstream Apache-2.0 licence](Lean/PEqualNP/LICENSE) covers that definition file and its copy in the generated batch. Original contributions remain rights-reserved. The archived OpenGoat task statements are included for type comparisons with their source identifiers.

This is a preprint. AI assistance is disclosed in §15. The author welcomes external reproduction and review.
