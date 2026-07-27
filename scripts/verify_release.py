#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sanjit Singh Mehat
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed release gate for Replay Obstruction Formal Core."""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
EXPECTED_MODULES = {
    "ReplayCore.lean",
    "StrongReplay.lean",
    "ObservationObstruction.lean",
    "UniversalBarrier.lean",
    "Examples.lean",
    "AxiomCheck.lean",
}
EXPECTED_TARGETS = {
    "ReplayCore",
    "StrongReplay",
    "ObservationObstruction",
    "UniversalBarrier",
    "Examples",
    "AxiomCheck",
}
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
EXPECTED_DEPENDENCIES = {
    "mathlib": (
        "https://github.com/leanprover-community/mathlib4",
        "5450b53e5ddc75d46418fabb605edbf36bd0beb6",
    ),
    "plausible": (
        "https://github.com/leanprover-community/plausible",
        "86210d4ad1b08b086d0bd638637a75246523dbb8",
    ),
    "LeanSearchClient": (
        "https://github.com/leanprover-community/LeanSearchClient",
        "c5d5b8fe6e5158def25cd28eb94e4141ad97c843",
    ),
    "importGraph": (
        "https://github.com/leanprover-community/import-graph",
        "cdab3938ccabbdb044be6896e251b5814bec932e",
    ),
    "proofwidgets": (
        "https://github.com/leanprover-community/ProofWidgets4",
        "2db6054a44326f8c0230ee0570e2ddb894816511",
    ),
    "aesop": (
        "https://github.com/leanprover-community/aesop",
        "f0c6e183ea26531e82773feb4b73ab6595ca17a5",
    ),
    "Qq": (
        "https://github.com/leanprover-community/quote4",
        "1cc7e819b9b9bc1e87c9edcccb62e0269e00a809",
    ),
    "batteries": (
        "https://github.com/leanprover-community/batteries",
        "5c57f3857ba81924a88b2cdf4f062e34ec04ff11",
    ),
    "Cli": (
        "https://github.com/leanprover/lean4-cli",
        "13567aed1ac4f12aea9484178e07e51f8c9f7658",
    ),
}
EXPECTED_AXIOM_THEOREMS = {
    "ReplayObstruction.observation_mismatch_prevents_step_relation",
    "ReplayObstruction.initially_covered_bisimulation_relates_every_trace_position",
    "ReplayObstruction.initially_covered_bisimulation_has_full_prefix_depth",
    "ReplayObstruction.validated_prefix_depth_gap_refutes_initially_covered_bisimulation",
    "ReplayObstruction.prefix_depth_gap_refutes_initially_covered_bisimulation",
    "ReplayObstruction.strong_replay_implies_initially_covered_bisimulation",
    "ReplayObstruction.strong_replay_language_included_in_initially_covered_bisimulation",
    "ReplayObstruction.no_matching_observation_successor_refutes_initially_covered_bisimulation",
    "ReplayObstruction.validated_no_matching_observation_successor_refutes_initially_covered_bisimulation",
    "ReplayObstruction.unmatched_initial_state_yields_depth_one_gap",
    "ReplayObstruction.Examples.toy_trace_has_no_initially_covered_bisimulation",
    "ReplayObstruction.Examples.toy_initial_is_unmatched",
    "ReplayObstruction.Examples.toy_prefix_depth_gap",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROHIBITED_LEAN_TOKENS = re.compile(r"\b(sorry|admit|axiom|unsafe)\b")


def fail(message: str) -> None:
    raise SystemExit(message)


def run(command: list[str]) -> str:
    completed = subprocess.run(
        command,
        cwd=ROOT,
        check=False,
        capture_output=True,
        text=True,
    )
    output = completed.stdout + completed.stderr
    if completed.returncode != 0:
        sys.stderr.write(output)
        fail(
            f"release gate command failed ({completed.returncode}): "
            f"{' '.join(command)}"
        )
    return output


def verify_source_boundary() -> None:
    modules = {
        path.relative_to(ROOT).as_posix() for path in ROOT.rglob("*.lean")
        if ".lake" not in path.parts
    }
    if modules != EXPECTED_MODULES:
        fail(
            f"Lean source boundary changed: expected {sorted(EXPECTED_MODULES)}, "
            f"found {sorted(modules)}"
        )

    for path in ROOT.rglob("*"):
        if ".lake" in path.parts:
            continue
        if path.is_symlink():
            fail(f"source-tree symlink is not allowed: {path}")

    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    if toolchain != EXPECTED_TOOLCHAIN:
        fail(f"toolchain mismatch: expected {EXPECTED_TOOLCHAIN}, found {toolchain}")

    lakefile = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    root_name = re.search(r'^name\s*=\s*"([^"]+)"', lakefile, re.MULTILINE)
    if not root_name or root_name.group(1) != "replay_obstruction_formal_core":
        fail("Lake configuration root name mismatch")
    target_block = re.search(
        r"defaultTargets\s*=\s*\[(.*?)\]", lakefile, re.DOTALL
    )
    if not target_block:
        fail("Lake configuration has no defaultTargets")
    targets = set(re.findall(r'"([^"]+)"', target_block.group(1)))
    libraries = set(
        re.findall(
            r'\[\[lean_lib\]\]\s*name\s*=\s*"([^"]+)"',
            lakefile,
            re.MULTILINE,
        )
    )
    if targets != EXPECTED_TARGETS or libraries != EXPECTED_TARGETS:
        fail(
            "registered/default target mismatch: "
            f"targets={sorted(targets)}, libraries={sorted(libraries)}"
        )
    require_blocks = re.findall(
        r"\[\[require\]\](.*?)(?=\n\[\[|\Z)", lakefile, re.DOTALL
    )
    if len(require_blocks) != 1:
        fail(f"expected one Lake dependency declaration, found {len(require_blocks)}")
    required_name = re.search(r'^name\s*=\s*"([^"]+)"', require_blocks[0], re.MULTILINE)
    required_scope = re.search(
        r'^scope\s*=\s*"([^"]+)"', require_blocks[0], re.MULTILINE
    )
    required_rev = re.search(r'^rev\s*=\s*"([^"]+)"', require_blocks[0], re.MULTILINE)
    observed_require = (
        required_name.group(1) if required_name else None,
        required_scope.group(1) if required_scope else None,
        required_rev.group(1) if required_rev else None,
    )
    expected_require = ("mathlib", "leanprover-community", "v4.30.0-rc2")
    if observed_require != expected_require:
        fail(
            f"Lake dependency declaration mismatch: expected {expected_require}, "
            f"found {observed_require}"
        )

    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    if manifest.get("name") != "replay_obstruction_formal_core":
        fail("Lake manifest root name mismatch")
    observed_dependencies = {
        package["name"]: (package["url"], package["rev"])
        for package in manifest.get("packages", [])
    }
    if observed_dependencies != EXPECTED_DEPENDENCIES:
        fail(
            "dependency closure mismatch: "
            f"expected {EXPECTED_DEPENDENCIES}, found {observed_dependencies}"
        )

    for path in ROOT.rglob("*.lean"):
        if ".lake" in path.parts:
            continue
        text = path.read_text(encoding="utf-8")
        match = PROHIBITED_LEAN_TOKENS.search(text)
        if match:
            line = text.count("\n", 0, match.start()) + 1
            fail(f"prohibited token {match.group(1)!r} in {path.name}:{line}")

    for path in ROOT.rglob("*"):
        if not path.is_file() or ".lake" in path.parts:
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        local_home_marker = "/" + "Users" + "/"
        file_uri_marker = "file:" + "//"
        if local_home_marker in text or file_uri_marker in text:
            fail(f"local absolute path leaked into release source: {path}")


def parse_axiom_report(output: str) -> dict[str, set[str]]:
    observed: dict[str, set[str]] = {}
    for theorem in re.findall(
        r"'([^']+)' does not depend on any axioms", output
    ):
        observed[theorem] = set()
    for theorem, raw_axioms in re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, re.DOTALL
    ):
        observed[theorem] = {
            item.strip() for item in raw_axioms.split(",") if item.strip()
        }
    return observed


def verify_axioms() -> None:
    output = run(["lake", "env", "lean", "AxiomCheck.lean"])
    observed = parse_axiom_report(output)
    if set(observed) != EXPECTED_AXIOM_THEOREMS:
        fail(
            "axiom report theorem set mismatch: "
            f"expected {sorted(EXPECTED_AXIOM_THEOREMS)}, "
            f"found {sorted(observed)}"
        )
    unexpected = {
        theorem: sorted(axioms - ALLOWED_AXIOMS)
        for theorem, axioms in observed.items()
        if axioms - ALLOWED_AXIOMS
    }
    if unexpected:
        fail(f"unexpected theorem axioms: {unexpected}")
    print(output.strip())


def main() -> int:
    verify_source_boundary()
    print(run(["lake", "--no-cache", "--rehash", "--reconfigure", "--wfail", "build"]).strip())
    verify_axioms()
    print("RELEASE_GATE=PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
