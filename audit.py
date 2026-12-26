"""Run python audit.py after lake build, or --static for sources only."""

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
THEOREMS = [
    "CZ.extract_iff_dense",
    "CZ.finite_extraction",
    "CZ.rate_tendsto",
    "CZ.dense_rate_tendsto",
    "CZ.r_neg_one",
    "Gen.common_right",
    "Gen.mass_pow",
    "Gen.matrix_cases",
    "Gen.ex_bound",
    "Gen.pure_batch",
    "Gen.best_mem",
    "Gen.achieve",
    "Gen.pure_limit",
    "Gen.assisted_limit",
    "Gen.block_rate",
    "Gen.cz_pure_limit",
    "Gen.cz_pure_finite",
    "Gen.cz_pure_quadratic",
    "Gen.cz_2922",
    "Gen.family_limit",
    "Gen.family_rate",
    "Gen.support_rate",
    "Gen.support_pure_limit",
    "Gen.zero_mass",
    "Gen.zero_limit",
    "Gen.zero_rate",
    "Gen.zero_pure_limit",
    "Gen.all_parameters",
    "checked2922",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

# Screen the published proof files for unfinished proofs, trust bypasses,
# metaprogramming and interactive diagnostics. Lean checks actual dependencies.
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axioms?|unsafe|partial|implemented_by|extern|"
    r"native_decide|native|trustCompiler|skipKernelTC|"
    r"ofReduceBool|ofReduceNat|reduceBool|reduceNat|"
    r"run_cmd|run_tac|run_elab|elab|elab_rules|macro|macro_rules|"
    r"trace|trace_state|dbg_trace|dbgTrace|logInfo|logWarning|"
    r"exact\?|apply\?|simp\?|simpa\?|aesop\?|rw\?|hint)(?![\w'])"
    r"|#\s*[a-zA-Z_]\w*"
)
TRIVIA = re.compile(r'--[^\n]*|/-|"(?:\\.|[^"\\])*"', re.DOTALL)
DELIMITER = re.compile(r"/-|-/")


def code_only(source):
    """Mask comments and strings while retaining source locations."""
    chars = list(source)
    pos = 0
    while match := TRIVIA.search(source, pos):
        pos = match.end()
        if match.group() == "/-":
            depth = 1
            while depth:
                delim = DELIMITER.search(source, pos)
                if not delim:
                    line = source.count("\n", 0, match.start()) + 1
                    raise ValueError(f"unclosed comment at line {line}")
                depth += 1 if delim.group() == "/-" else -1
                pos = delim.end()
        chars[match.start():pos] = re.sub(r"[^\n]", " ", source[match.start():pos])
    return "".join(chars)


def check_sources(root):
    modules = [root / "ZeroCorner.lean"]
    for name in ("CZ", "Gen"):
        files = sorted((root / name).rglob("*.lean"))
        if not files:
            raise ValueError(f"No Lean modules found under {name}/")
        modules.extend([root / f"{name}.lean", *files])
    issues = []
    for path in modules:
        code = code_only(path.read_text(encoding="utf-8-sig"))
        for match in FORBIDDEN.finditer(code):
            line = code.count("\n", 0, match.start()) + 1
            issues.append(f"{path.relative_to(root)}:{line}: {match.group()}")
    if issues:
        raise ValueError("\n".join(issues))
    print(f"Source audit passed for {len(modules)} files.")


def check_report(output, theorem):
    prefix = re.escape(f"'{theorem}'")
    reports = re.findall(
        rf"^{prefix} (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
        output, re.MULTILINE,
    )
    if len(reports) != 1:
        raise ValueError(f"Expected one axiom report for {theorem}.")
    names = {s.strip() for s in reports[0].split(",")} if reports[0] else set()
    unexpected = names - ALLOWED
    if unexpected:
        raise ValueError("Unexpected axioms: " + ", ".join(sorted(unexpected)))


def check_axioms():
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        probe = Path(folder) / "Audit.lean"
        probe.write_text(
            "import CZ\nimport Gen\nimport ZeroCorner\n"
            "example : CZ.r (-1) = 2 := CZ.r_neg_one\n"
            "example : CZ.r 0 = Real.logb 2 3 := Gen.zero_rate\n"
            "open Filter Topology\n"
            "example : Tendsto (fun k : ℕ => Real.logb 2 (Gen.czBest k) / k) "
            "atTop (𝓝 2) := Gen.cz_pure_limit\n"
            "set_option exponentiation.threshold 4096 in\n"
            "theorem checked2922 : CZ.feasible 2922 1 (2^2197) (2^2197) := Gen.cz_2922\n"
            + "".join(f"#print axioms {name}\n" for name in THEOREMS),
            encoding="utf-8",
        )
        result = subprocess.run(
            ["lake", "env", "lean", str(probe)], cwd=ROOT,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
        )
    print(result.stdout, end="")
    if result.returncode:
        raise ValueError("Lean failed. Run lake build before auditing.")
    for theorem in THEOREMS:
        check_report(result.stdout, theorem)
    print("Axiom audit passed. Allowed axioms: " + ", ".join(sorted(ALLOWED)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static", action="store_true", help="only scan Lean sources")
    args = parser.parse_args()
    try:
        check_sources(ROOT)
        if not args.static:
            check_axioms()
    except (OSError, ValueError) as exc:
        sys.exit(f"Audit failed: {exc}")
