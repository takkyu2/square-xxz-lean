"""Audit the independent statement, the two comparator views and the proof inventory."""
from pathlib import Path
import hashlib
import json
import re

AX = ["propext", "Classical.choice", "Quot.sound"]
ROOT = Path(__file__).resolve().parents[1]
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
SCHEMA = "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"
SOURCES = ["Model","PlateauModel","ResponseModel","StaggerModel","HardModel","PlaneModel","DelayModel","PhaseModel","PeriodModel","SphereModel","TimeModel","HeatModel","AxisModel","DecayModel"]
BANNED = re.compile(
    r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|sorryAx|ofReduceBool|"
    r"ofReduceNat|unsafe|meta|run_tac|run_cmd|elab|macro|opaque|partial|set_heartbeats)\b")
OPEN = """@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareXXZ

"""


def require(test, message):
    if not test:
        raise SystemExit(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def compact_part(text):
    # Only drop the empty separator immediately before each declaration docstring.
    # The definition bodies are compared byte for byte in both comparator modules.
    return text.replace("\n\n/-- ", "\n/-- ")


def proof_model():
    # Ranges in the in-tree standalone XY source. Exclude all K=0 specializations.
    lines = read("XY/Model.lean").splitlines(keepends=True)
    parts = [(38, 94), (107, 109), (114, 117), (128, 151), (163, 168), (174, 188)]
    model = compact_part("".join("".join(lines[a-1:b]) for a, b in parts))
    for name in SOURCES:
        body = read("XXZ/" + name + ".lean").split("namespace XY.Square\n\n", 1)[1]
        require(body.endswith("end XY.Square\n"), "Bad model namespace in " + name)
        model += compact_part(body.removesuffix("end XY.Square\n"))
    return model


def statement_check():
    raw = (ROOT / "Challenge.lean").read_bytes()
    spec = raw.decode("utf-8")
    lines = len(raw.splitlines())
    size = len(raw)
    require(lines <= 1000 and size <= 100 * 1024,
            f"Oversize Challenge.lean ({lines} lines, {size} bytes)")
    print(f"Challenge.lean uses {lines}/1000 lines and {size}/102400 bytes", flush=True)
    headers = "module\n\npublic import Mathlib\n\n"
    require(spec.startswith(headers + "/-!\n") and
            re.fullmatch(r"/-!\n(?:(?!-/).)*-/\n\n", spec[len(headers):].split(OPEN)[0], re.S),
            "The statement must import only Mathlib")
    model = proof_model()
    body = spec.split(OPEN, 1)[1]
    require(body.startswith(model), "Proof-side definitions differ from Challenge.lean")
    end = "end SquareXXZ\n"
    require(body.endswith(end), "Bad specification namespace")
    goal = body[len(model):-len(end)]
    parser = re.compile(r"/-- [^\n]* -/\ntheorem (\w+) :(?:\n    | )(.*?) := by sorry\n", re.S)
    entries = list(parser.finditer(goal))
    require("".join(m[0] for m in entries) == goal, "Unrecognized statement in Challenge.lean")
    require(len(re.findall(r"\bsorry\b", spec)) == len(entries), "Invalid proof slots")
    names = ["SquareXXZ." + m[1] for m in entries]
    require(names and len(names) == len(set(names)), "Invalid theorem inventory")
    sol = "module\n\npublic import Mathlib\npublic import XXZ.Results\n\n" + OPEN + model
    proofs = read("XXZ/Results.lean")
    require(re.findall(r"^theorem (\w+)", proofs, re.M) == [m[1] for m in entries],
            "The proof inventory differs from the specification")
    for m in entries:
        head = f"theorem {m[1]} :\n    {m[2]} :="
        tail = f"XY.Square.Results.{m[1]}\n\n"
        sol += head + "\n  " + tail
        require("\n" + head in proofs, "Internal type mismatch at " + m[1])
    require(read("Solution.lean") == sol + end, "Solution declaration mismatch")
    manifest = "module\n\nimport Solution\n\nset_option pp.fullNames true\n\n"
    require(read("Axioms.lean") == manifest + "".join("#print axioms " + n + "\n" for n in names),
            "Axioms.lean is out of sync")
    require(json.loads(read("comparator.json")) ==
            dict(challenge_module="Challenge", solution_module="Solution",
                 theorem_names=names, permitted_axioms=AX), "Bad comparator target list")
    return names


def metadata(names):
    obj = json.loads(read("formalization.yaml"))
    require(obj["version"] == "v0.4" and obj["alignment"]["targets"] == names,
            "Stale alignment or wrong version")
    status = obj["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0 and status["axioms"] == AX,
            "Incorrect proof status")
    require(status["main_results"] == [
        dict(declaration=name, file="Solution.lean", sorry_count=0, axioms=AX,
             comparator_config="comparator.json", literature_dependencies=[]) for name in names],
        "Incorrect result manifest")
    return obj


def schema_validate(obj):
    import jsonschema
    path = ROOT / ".lake/audit/v0.4.schema.json"
    if not path.is_file():
        from urllib.request import urlopen
        url = "https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/"
        with urlopen(url + path.name, timeout=40) as stream:
            data = stream.read()
        require(hashlib.sha256(data).hexdigest() == SCHEMA, "Schema digest mismatch")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == SCHEMA, "Unpinned schema")
    jsonschema.validate(obj, json.loads(data))


def sources():
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    packages = json.loads(read("lake-manifest.json"))["packages"]
    require([(p["inputRev"], p["rev"]) for p in packages if p["name"] == "mathlib"] ==
            [("v4.36.0", MATHLIB)], "Mathlib pin mismatch")
    imports = {}
    proof = {p.relative_to(ROOT) for part in ["XY", "XXZ"] for p in (ROOT / part).rglob("*.lean")}
    proof.add(Path("Solution.lean"))
    extra = {Path(s + ".lean") for s in ["Challenge", "Axioms"]}
    diag = Path("scripts/Interface.lean")
    allowed = proof | extra
    expected = allowed | {diag}
    seen = set()
    for top in ROOT.iterdir():
        if top.name in [".lake", ".git"]:
            continue
        require(not top.is_symlink(), f"Symlink in source tree {top}")
        for path in ([top] if top.is_file() else top.rglob("*")):
            require(not path.is_symlink(), f"Symlink in source tree {path}")
            if path.suffix == ".lean":
                seen.add(path.relative_to(ROOT))
    require(seen == expected, f"Unknown or missing source files {seen ^ expected}")
    for path in sorted(expected):
        code = read(path)
        require(code.startswith("module\n"), f"Unexpected header in {path}")
        if path == Path("Challenge.lean"):
            code = code.replace(" := by sorry\n", "\n")
        bad = BANNED.search(code)
        if bad:
            raise SystemExit(f"{path} contains forbidden token {bad[0]}")
        if path == diag:
            continue
        deps = set()
        for name in re.findall(r"^(?:public )?import (\S+)", code, re.M):
            if name == "Mathlib" or name.startswith("Mathlib."):
                continue
            dep = Path(name.replace(".", "/") + ".lean")
            require(dep in allowed, f"Invalid import of {dep} in {path}")
            deps.add(dep)
        imports[path] = deps
    frontier = [Path("Solution.lean")]
    reached = set()
    while frontier:
        path = frontier.pop()
        if path not in reached:
            reached.add(path)
            frontier.extend(imports[path])
    require(proof == reached, f"Unexpected proof closure {proof ^ reached}")
    return imports


def audit():
    names = statement_check()
    imports = sources()
    obj = metadata(names)
    return names, imports, obj


if __name__ == "__main__":
    targets, code, metadata_obj = audit()
    schema_validate(metadata_obj)
    print(f"Checked {len(targets)} target types, {len(code)} modules and v0.4 metadata")
