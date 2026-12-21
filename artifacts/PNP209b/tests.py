"""Reproduce the certificate, replay ten proofs, and reject four damaged inputs."""
import json
import pathlib
import tempfile

from check import check
from five import run

base = pathlib.Path(__file__).resolve().parent
reference = base / "gm115.json"
check(reference)
with tempfile.TemporaryDirectory() as folder:
    trace = pathlib.Path(folder) / "test.json"
    for mutation in ["self", "badedge", "overdegree", "last"]:
        k, log, last = json.loads(reference.read_text())
        if mutation == "self":
            log[0] = ["neg", 0]
        elif mutation == "badedge":
            log[0] = ["edge", 0, 2]
        elif mutation == "overdegree":
            for i in range(1, 6):
                log[i] = ["x", i-1, 0]
        else:
            log[-1] = ["field", 1]
        trace.write_text(json.dumps([k, log, last]))
        try:
            check(trace)
        except ValueError as err:
            print("rejected", mutation, err)
        else:
            raise RuntimeError(mutation + " accepted")
    for k in range(3, 22, 2):
        run(k, trace)
        if k == 11 and reference.read_bytes() != trace.read_bytes():
            raise RuntimeError("GM(11,5) is not reproducible")
        check(trace)
print("All tests passed")
