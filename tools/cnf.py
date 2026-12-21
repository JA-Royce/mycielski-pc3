"""Direct SAT replay on DIMACS, without a graph model or a solver library.

Bit i in buckets[j] means clause i is open with j unassigned literals.
An assignment removes satisfied clauses and shifts each falsified clause
one bucket down. Unit clauses force a branch. All other splits try both values.
"""
from collections import Counter
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "artifacts/PNP209/data"


def read(name, count):
    header, *rows = (DATA / name).read_text().splitlines()
    if header.split() != ["p", "cnf", "230", str(count)] or len(rows) != count:
        raise ValueError("bad header or row count")
    result = []
    for row in rows:
        *a, stop = map(int, row.split())
        if (stop != 0 or len(a) not in (2, 3) or len(set(map(abs, a))) != len(a)
                or any(abs(x) not in range(1, 231) for x in a)):
            raise ValueError("bad DIMACS row")
        result.append(tuple(a))
    return result


def satisfiable(clauses):
    occ = Counter()
    buckets = [0] * 4
    counts = Counter()
    for i, clause in enumerate(clauses):
        buckets[len(clause)] |= 1 << i
        for x in clause:
            occ[x] |= 1 << i
            counts[abs(x)] += 1
    order = sorted(counts, key=lambda t: (-counts[t], t))
    nodes = 0

    def visit(unit, two, three, fixed):
        nonlocal nodes
        nodes += 1
        while unit | two | three:
            if unit:
                i = (unit & -unit).bit_length() - 1
                x = next(a for a in clauses[i] if not fixed & (1 << abs(a)))
            else:
                active = two | three
                x = next(t for t in order if not fixed & (1 << t)
                         and active & (occ[t] | occ[-t]))
                if visit(two & occ[-x],
                         (two & ~(occ[x] | occ[-x])) | (three & occ[-x]),
                         three & ~(occ[x] | occ[-x]), fixed | (1 << x)):
                    return True
                x = -x
            if unit & occ[-x]:
                return False
            untouched = ~(occ[x] | occ[-x])
            unit, two, three = ((unit & untouched) | (two & occ[-x]),
                                (two & untouched) | (three & occ[-x]),
                                three & untouched)
            fixed |= 1 << abs(x)
        return True

    answer = visit(*buckets[1:], 0)
    return answer, nodes


def main():
    full = read("shift9.cnf", 771)
    core = read("core.cnf", 214)
    if Counter(core) - Counter(full):
        raise ValueError("not a subformula")
    for clauses in (core, full):
        sat, nodes = satisfiable(clauses)
        if sat:
            raise ValueError("unexpected model")
        print("UNSAT", len(clauses), "clauses,", nodes, "search nodes", flush=True)
    models = (DATA / "private214.tsv").read_text().splitlines()
    if len(models) != 214:
        raise ValueError("missing deletion models")
    for i, row in enumerate(models):
        index, bits = row.split()
        if int(index) != i + 1 or len(bits) != 230 or set(bits) - set("01"):
            raise ValueError("bad witness")
        true = {n if b == "1" else -n for n, b in enumerate(bits, 1)}
        defects = [j for j, c in enumerate(core) if true.isdisjoint(c)]
        if defects != [i]:
            raise ValueError(("bad deletion", i))
    for i in (0, 106, 213):
        if not satisfiable(core[:i] + core[i+1:])[0]:
            raise ValueError("positive control failed")
    print("PASS strict submultiset, 214 single-deletion models, 3 SAT controls")


if __name__ == "__main__":
    main()
