#!/bin/sh
set -eu

# The official Elan installer consumes the project's lean-toolchain pin.
if ! command -v elan > /dev/null; then
    case "$(uname -s)-$(uname -m)" in
        Linux-x86_64)
            platform=x86_64-unknown-linux-gnu
            digest=42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63
            ;;
        Darwin-arm64)
            platform=aarch64-apple-darwin
            digest=7ad829861392c718dfebde3a83b5c8508df47be02af68894b094b0b3952616e5
            ;;
        *) echo "Unsupported Elan platform" >&2; exit 1 ;;
    esac
    stage=$(mktemp -d "${RUNNER_TEMP:-/tmp}/chrono-elan.XXXXXXXX")
    trap 'rm -rf "$stage"' EXIT
    archive="elan-$platform.tar.gz"
    curl --fail --silent --show-error --location \
        "https://github.com/leanprover/elan/releases/download/v4.2.4/$archive" \
        --output "$stage/$archive"
    (cd "$stage" && printf '%s  %s\n' "$digest" "$archive" | shasum -a 256 -c -)
    tar -xzf "$stage/$archive" -C "$stage" elan-init
    "$stage/elan-init" --default-toolchain none --no-modify-path -y
    export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
fi

# Fetch only the transitive closure of the three certificates' direct imports.
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get \
    Mathlib.Algebra.Module.Pi \
    Mathlib.Algebra.Module.Submodule.Basic \
    Mathlib.Data.Complex.Basic \
    Mathlib.Data.Fin.VecNotation \
    Mathlib.LinearAlgebra.Span.Basic \
    Mathlib.LinearAlgebra.StdBasis \
    Mathlib.Tactic.FieldSimp \
    Mathlib.Tactic.FinCases \
    Mathlib.Tactic.LinearCombination \
    Mathlib.Tactic.NormNum \
    Mathlib.Tactic.Ring

# Seed the dependency cache for the registered offline exact-search operation.
mise exec -- uv run --no-project --no-python-downloads \
    --with-requirements .chrono-harness/ci/exact-requirements.txt \
    python -c 'import sympy'
if [ -n "${GITHUB_PATH:-}" ]; then
    dirname "$(command -v lake)" >> "$GITHUB_PATH"
fi
