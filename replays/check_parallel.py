#!/usr/bin/env python3
"""Run hardened parallel Lean 4.36.0 kernel attestation (scripts/Parallel.lean) on the 6 B(3,14) controls."""
import argparse
import json
import os
import re
import subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile
from time import perf_counter

REPO = Path(__file__).resolve().parents[1]
REQUEST = Path("replays/book-ramsey-3-14.json")
CHECKER = Path("scripts/Parallel.lean")
CHECKER_SHA256 = "46e54a131d52d8ed341147ab3cf32de232bf96e85bdcb5e7e9d0a89fc5f4017c"
PROOF = "LeapsInBounds.Proofs.B314."
TRUSTED = "LeapsInBounds.Statements.BookRamsey"
UPPER = "LeapsInBounds.BookRamsey.UpperBound"
MATCH = PROOF + "StatementMatch"
CONTROLS = {
    "upper": (TRUSTED, UPPER, PROOF + "FullP", PROOF + "Search.upper32"),
    "mathlib": (TRUSTED, UPPER, PROOF + "FullP", PROOF + "Search.upper32_mathlib"),
    "statement-match": (MATCH, MATCH + ".statementMatch", MATCH, MATCH + ".statement"),
}


def json_object(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Duplicate JSON key")
    return result


def validate_request(request):
    expected = [
        {
            "id": f"{label}-{size}",
            "statementModule": statement_module,
            "statement": statement,
            "args": [3, 14, size],
            "proofModule": proof_module,
            "theorem": theorem,
        }
        for size in (32, 31)
        for label, (statement_module, statement, proof_module, theorem) in CONTROLS.items()
    ]
    if request != expected:
        raise ValueError("Replay request differs from the six expected controls")


def validate_output(output):
    errors = json.loads(output, object_pairs_hook=json_object)
    if not isinstance(errors, dict):
        raise ValueError("Checker output must be a JSON object")
    negative_ids = {f"{label}-31" for label in CONTROLS}
    positive_errors = {key: value for key, value in errors.items() if key not in negative_ids}
    if positive_errors != {} or set(errors) != negative_ids:
        raise ValueError("Expected no positive errors and exactly three negative errors")

    args = " ".join(f"(OfNat.ofNat.{{0}} Nat {n} (instOfNatNat {n}))" for n in (3, 14, 31))
    for label, (_, statement, _, theorem) in CONTROLS.items():
        message = errors[f"{label}-31"]
        expected = f"`{statement} {args}`"
        pattern = rf"{re.escape(theorem)} has type `[^`]+`, not {re.escape(expected)}"
        if not isinstance(message, str) or not re.fullmatch(pattern, message):
            raise ValueError(f"{label}-31 did not produce the expected type mismatch")
    return errors


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("LEAN_NUM_THREADS", "8")), choices=range(1, 11))
    args = parser.parse_args()

    request_bytes = (REPO / REQUEST).read_bytes()
    validate_request(json.loads(request_bytes, object_pairs_hook=json_object))
    actual_sha = sha256((REPO / CHECKER).read_bytes()).hexdigest()
    if actual_sha != CHECKER_SHA256:
        raise ValueError(f"Checker SHA-256 mismatch: {actual_sha} != {CHECKER_SHA256}")

    command = ["lake", "env", "lean", "-j", str(args.jobs), "--run", str(CHECKER), "--jobs", str(args.jobs), str(REQUEST)]
    start = perf_counter()
    run = subprocess.run(command, cwd=REPO, capture_output=True, text=True, check=True)
    seconds = round(perf_counter() - start, 3)
    errors = validate_output(run.stdout)
    result = {
        "command": command,
        "returncode": run.returncode,
        "replay_seconds": seconds,
        "checker_sha256": CHECKER_SHA256,
        "request_sha256": sha256(request_bytes).hexdigest(),
        "positive_errors": {},
        "negative_errors": errors,
        "stdout": run.stdout,
    }
    destination = REPO / REQUEST.with_name("author-result.json")
    with NamedTemporaryFile("w", dir=destination.parent, encoding="utf-8", delete=False) as out:
        temporary = Path(out.name)
        try:
            out.write(json.dumps(result, indent=2) + "\n")
            out.close()
            temporary.replace(destination)
        finally:
            temporary.unlink(missing_ok=True)
    print(f"Six parallel replay controls passed in {seconds} seconds (jobs={args.jobs})")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
