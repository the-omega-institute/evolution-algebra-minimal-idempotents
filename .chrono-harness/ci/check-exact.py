"""Reproduce the published result with the original exact-search entry point."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
from shutil import copyfile
from tempfile import TemporaryDirectory

search = Path("scripts/exact_search.py")
expected = search.with_name("exact_results.json").read_bytes()

with TemporaryDirectory(prefix="evolution-exact-") as directory:
    script = Path(directory) / search.name
    copyfile(search, script)
    output = StringIO()
    with redirect_stdout(output):
        runpy.run_path(str(script), run_name="__main__")
    print(output.getvalue(), end="")
    generated = script.with_name("exact_results.json").read_bytes()

if generated != expected:
    raise SystemExit("scripts/exact_search.py did not reproduce scripts/exact_results.json")
if output.getvalue().encode("utf-8") != generated:
    raise SystemExit("Exact search stdout differs from its generated JSON")
