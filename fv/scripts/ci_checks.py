"""Text-level checks of the formalization that need no Lean build.

Run from the repository root or from fv/:  python3 -I fv/scripts/ci_checks.py
Add --update-reviewed to rewrite fv/REVIEWED after reviewing the Surface/ changes.

The checks are the gates of fv/plans/review-guide.md (CI) that can run on source text:
  1. every Surface/ file, and every hand-written file of Refinement/ that the statement
     of the refinement theorem depends on, matches its hash in REVIEWED;
  2. no `sorry` in any file;
  3. the standard-model modules (Roadmap/, Bonsai/) do not import, even transitively,
     the oracle declaration Surface.Oracle or anything under ROM/;
  4. no `axiom` declaration and no use of `native_decide` or `bv_decide` (outside comments);
  5. Audit.lean imports, directly or transitively, every module that carries a
     `@[roadmap "ID"]` tag, so that `#roadmap_report` sees it.
The release-theorem and axiom checks need a build and run in Audit.lean.
"""

import hashlib
import re
import sys
from pathlib import Path

FV = Path(__file__).resolve().parent.parent
LOCAL_ROOTS = ("Surface", "Roadmap", "Bonsai", "ROM", "Numerics", "Audit", "Vectors")
STANDARD_MODEL = ("Roadmap", "Bonsai")
SKIP_DIRS = {".lake", "Refinement"}
# The trusted files of the refinement package: the statements of the verifier and of the signer,
# the conversions they use, and the definitions of the BLAKE2 boundary src/primitive.rs.
REVIEWED_REFINEMENT = (
    "Refinement/Extracted/FunsExternal.lean",
    "Refinement/Extracted/TypesExternal.lean",
    "Refinement/Refinement/Bytes.lean",
    "Refinement/Refinement/SignerStatement.lean",
    "Refinement/Refinement/Statement.lean",
    "Refinement/Refinement/Values.lean",
)


def lean_files():
    for path in sorted(FV.rglob("*.lean")):
        rel = path.relative_to(FV)
        if rel.parts[0] in SKIP_DIRS:
            continue
        yield rel


def module_name(rel):
    return ".".join(rel.with_suffix("").parts)


def surface_hashes():
    reviewed = [rel for rel in lean_files() if rel.parts[0] == "Surface"]
    reviewed += [Path(name) for name in REVIEWED_REFINEMENT]
    lines = []
    for rel in reviewed:
        digest = hashlib.sha256((FV / rel).read_bytes()).hexdigest()
        lines.append(f"{digest}  {rel.as_posix()}")
    return lines


def check_reviewed(update):
    record = FV / "REVIEWED"
    text = record.read_text()
    header = [line for line in text.splitlines() if line.startswith("#")]
    recorded = [line for line in text.splitlines() if line and not line.startswith("#")]
    current = surface_hashes()
    if update:
        record.write_text("\n".join(header + current) + "\n")
        print(f"REVIEWED: recorded {len(current)} files")
        return []
    errors = []
    for line in sorted(set(current) - set(recorded)):
        errors.append(f"REVIEWED: not reviewed: {line.split('  ', 1)[1]}")
    for line in sorted(set(recorded) - set(current)):
        errors.append(f"REVIEWED: stale entry: {line.split('  ', 1)[1]}")
    return errors


SORRY = re.compile(r"\bsorry\b")


def check_sorry():
    errors = []
    for rel in lean_files():
        code = strip_comments((FV / rel).read_text())
        for number, line in enumerate(code.splitlines(), 1):
            if SORRY.search(line):
                errors.append(f"sorry: {rel}:{number}")
    return errors


IMPORT = re.compile(r"^\s*import\s+(.+)$")


def imports(rel):
    names = []
    for line in (FV / rel).read_text().splitlines():
        match = IMPORT.match(line)
        if match:
            names.extend(match.group(1).split())
    return names


def check_rom_line():
    graph = {module_name(rel): imports(rel) for rel in lean_files()}
    forbidden = lambda name: name == "Surface.Oracle" or name.startswith("ROM.")
    errors = []
    for module in graph:
        if not module.startswith(tuple(root + "." for root in STANDARD_MODEL)):
            continue
        seen, stack, parent = {module}, [module], {}
        while stack:
            current = stack.pop()
            for dep in graph.get(current, []):
                if dep.split(".")[0] not in LOCAL_ROOTS or dep in seen:
                    continue
                seen.add(dep)
                parent[dep] = current
                if forbidden(dep):
                    chain = [dep]
                    while chain[-1] != module:
                        chain.append(parent[chain[-1]])
                    errors.append("ROM line: " + " <- ".join(chain))
                stack.append(dep)
    return errors


def strip_comments(text):
    """The Lean source with block comments (nested) and line comments blanked out."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


FORBIDDEN = (
    (re.compile(r"^\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable|unsafe)\s+)*axiom\s"),
     "axiom declaration"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bbv_decide\b"), "bv_decide"),
)


def check_forbidden():
    errors = []
    for rel in lean_files():
        code = strip_comments((FV / rel).read_text())
        for number, line in enumerate(code.splitlines(), 1):
            for pattern, what in FORBIDDEN:
                if pattern.search(line):
                    errors.append(f"{what}: {rel}:{number}")
    return errors


ROADMAP_TAG = re.compile(r"@\[[^\]]*\broadmap\s+\"")


def check_roadmap_imports():
    graph = {module_name(rel): imports(rel) for rel in lean_files()}
    seen, stack = {"Audit"}, ["Audit"]
    while stack:
        for dep in graph.get(stack.pop(), []):
            if dep in graph and dep not in seen:
                seen.add(dep)
                stack.append(dep)
    errors = []
    for rel in lean_files():
        if ROADMAP_TAG.search(strip_comments((FV / rel).read_text())):
            if module_name(rel) not in seen:
                errors.append(f"roadmap tag in a module that Audit.lean does not import: {rel}")
    return errors


def main():
    update = "--update-reviewed" in sys.argv[1:]
    errors = (check_reviewed(update) + check_sorry() + check_rom_line() + check_forbidden()
              + check_roadmap_imports())
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        print(f"{len(errors)} check(s) failed", file=sys.stderr)
        return 1
    print("fv checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
