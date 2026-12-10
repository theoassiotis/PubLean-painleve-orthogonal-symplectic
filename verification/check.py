"""Validate the source snapshot, local dependency graph and statement contracts."""
from pathlib import Path
import hashlib
import json
import re
import sys
import tomllib
from lean_lex import spans, token_hash, self_test

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHALLENGES = {"comparators/ComparatorChecks/Challenge.lean": 9,
              "comparators/ComparatorChecks/ChallengeLaplace.lean": 1}

def load(name):
    return json.loads((ROOT / name).read_text())

def validate():
    self_test()
    expected = {}
    for line in (ROOT / "verification/files.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        p = ROOT / name
        assert p.resolve().is_relative_to(ROOT) and p.is_file() and not p.is_symlink(), name
        assert hashlib.sha256(p.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    actual = {str(p.relative_to(ROOT)) for p in ROOT.rglob("*") if p.is_file()
              and not {".lake", ".git", "__pycache__"}.intersection(p.relative_to(ROOT).parts)}
    assert actual == set(expected) | {"verification/files.sha256"}, actual ^ set(expected)
    assert not (ROOT / ".github").exists()
    source = load("verification/source.json")
    assert (ROOT / "lean-toolchain").read_text().strip() == source["lean"]
    for name, info in load("verification/lean-sources.json").items():
        text = (ROOT / name).read_text()
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == info["sha256"], name
        assert token_hash(text) == info["executable_token_sha256"], name
    mathematical = {k: v["executable_token_sha256"]
                    for k, v in load("verification/lean-sources.json").items()
                    if k.startswith(("PainleveOrthogonalSymplectic", "vendor/"))}
    digest = hashlib.sha256(json.dumps(mathematical, sort_keys=True,
                                     separators=(",", ":")).encode()).hexdigest()
    assert digest == source["mathematical_source_sha256"]
    holes = {}
    modules = set()
    external = set(source["external_module_roots"])
    for p in ROOT.rglob("*.lean"):
        if {".lake", ".git"}.intersection(p.parts): continue
        text = p.read_text()
        for kind, value in spans(text):
            if kind == "identifier" and value in {"sorry", "admit", "axiom", "sorryAx"}:
                assert str(p.relative_to(ROOT)) in CHALLENGES and value == "sorry", p
                holes[str(p.relative_to(ROOT))] = holes.get(str(p.relative_to(ROOT)), 0) + 1
        # Modules may be rooted in package srcDir, such as the OV compatibility port.
        parts = p.relative_to(ROOT).with_suffix("").parts
        for i in range(len(parts)):
            modules.add(".".join(parts[i:]))
    assert holes == CHALLENGES, holes
    for p in ROOT.rglob("*.lean"):
        if {".lake", ".git"}.intersection(p.parts): continue
        text = "".join(t if k != "comment" else " " for k, t in spans(p.read_text()))
        for group in re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", text, re.M):
            for name in group.split():
                if name == "all": continue
                assert name in modules or name.split(".")[0] in external, (str(p), name)
    lock = load("lake-manifest.json")
    pins = {p["name"]: p["rev"] for p in lock["packages"] if p["type"] == "git"}
    locals_ = {p["name"].strip("«»"): p["dir"] for p in lock["packages"] if p["type"] == "path"}
    for package in lock["packages"]:
        if package["type"] == "git":
            assert package["url"].split("/")[3] in {"leanprover", "leanprover-community"}, package
            assert re.fullmatch("[0-9a-f]{40}", package["rev"])
        else:
            path = ROOT / package["dir"]
            assert path.resolve().is_relative_to(ROOT) and path.is_dir(), package
            assert (path / package["configFile"]).is_file(), package
    for config in ROOT.rglob("lakefile.toml"):
        if {".lake", ".git"}.intersection(config.relative_to(ROOT).parts):
            continue
        data = tomllib.loads(config.read_text())
        for req in data.get("require", []):
            if "path" in req:
                target = (config.parent / req["path"]).resolve()
                assert target.is_relative_to(ROOT), config
                assert target == (ROOT / locals_[req["name"]]).resolve(), (config, req)
            else:
                assert req["name"] in pins and req["rev"] == pins[req["name"]], (config, req)
    configured = []
    for suite in ["main", "support", "laplace"]:
        cfg = load(f"comparators/{suite}.json")
        assert set(cfg["permitted_axioms"]) == ALLOWED_AXIOMS
        assert not cfg.get("definition_names")
        configured.extend(cfg["theorem_names"])
    ledger = load("verification/statements.json")["statements"]
    assert len(configured) == len(set(configured)) == 10
    assert set(configured) == {s["declaration"] for s in ledger}
    for s in ledger:
        assert token_hash(s["signature"]) == s["signature_token_sha256"]
        for filename in ["Challenge", "Solution"]:
            tail = "Laplace" if s["declaration"].endswith(".lemma6_2") else ""
            text = (ROOT / f"comparators/ComparatorChecks/{filename}{tail}.lean").read_text()
            local = s["declaration"].split(".")[-1]
            match = re.search(r"^theorem " + local + r"\b[\s\S]*?(?= := by)", text, re.M)
            assert match and token_hash(match.group()) == s["signature_token_sha256"], local
    links = 0
    for p in ROOT.glob("*.md"):
        for target in re.findall(r"\]\(([^)]+)\)", p.read_text()):
            if "://" in target or target.startswith("#"): continue
            assert (p.parent / target.split("#")[0]).is_file(), (p, target)
            links += 1
    print(f"PASS — {len(expected)} file hashes, {len(load('verification/lean-sources.json'))} Lean sources, "
          f"{len(locals_)} local packages, {len(pins)} external pins, 10 statement contracts, {links} documentation links.")
    print("Source checks only. No Lean build, comparator or standalone kernel replay executed.")

if __name__ == "__main__":
    if not __debug__: raise SystemExit("Run without Python optimization.")
    validate()
