# The second Comparator setup: formal-conjectures

The first setup, `Challenge.lean` and `comparator.json` at the root, judges the proof against
its own five statements. This one judges it against the Riemann Hypothesis and the Generalized
Riemann Hypothesis as [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
states them, in
[`FormalConjectures/Millennium/RiemannHypothesis.lean`](https://github.com/google-deepmind/formal-conjectures/blob/d8d031d4998c78575159ccab9a7a9e95ce043883/FormalConjectures/Millennium/RiemannHypothesis.lean)
at commit `d8d031d4`.

- `FormalConjecturesChallenge.lean` is the challenge: the two theorems, copied, with `sorry` in
  place of the proofs.
- `formal-conjectures.json` is the config, and `formal-conjectures-export-targets.txt` the list
  of names given to `leanexport`.
- `FormalConjecturesStatement.lean` has the two definitions the GRH statement needs, for the
  solution side.
- `FormalConjecturesBridge.lean` proves that `PrimitiveDirichletLZerosOnLine` is equivalent to
  formal-conjectures' GRH.
- `FormalConjecturesSolution.lean` proves the two theorems from those of `src/Main.lean`.

The files were written for the first version of this repository, now the branch `alpoge`
([#88](https://github.com/leanprover-community/riemann-hypothesis/pull/88)). Their headers say
who wrote the statements and why each file is the way it is, and
[the notes on `alpoge`](https://github.com/leanprover-community/riemann-hypothesis/blob/756a70250dcba9162b99d4ea35c186558434c17e/verification/NOTES.md#formal-conjectures)
have the rest of the history.

## Checking it

The files are in no library of `lakefile.toml`, so `lake comparator` cannot build them itself.
Compile them with `lake env lean` and give it the exports. It needs Linux with
[bubblewrap](https://github.com/containers/bubblewrap).

```bash
export LEAN_ABORT_ON_PANIC=1        # as Comparator does

# in a clone where the proof has not been compiled, after `lake exe mathlib/cache get`
mkdir -p .lake/comparator
lake env lean --root=comparator \
  -o .lake/comparator/FormalConjecturesChallenge.olean comparator/FormalConjecturesChallenge.lean
LEAN_PATH="$PWD/.lake/comparator" lake env leanexport FormalConjecturesChallenge -- \
  $(cat comparator/formal-conjectures-export-targets.txt) > fc-challenge.export

# wherever you build the proof, after `lake build Main`
mkdir -p .lake/comparator
for m in FormalConjecturesStatement FormalConjecturesBridge FormalConjecturesSolution; do
  LEAN_PATH="$PWD/.lake/comparator" lake env lean --root=comparator \
    -o ".lake/comparator/$m.olean" "comparator/$m.lean"
done
LEAN_PATH="$PWD/.lake/comparator" lake env leanexport FormalConjecturesSolution -- \
  $(cat comparator/formal-conjectures-export-targets.txt) > fc-solution.export

# in the clone: `lake comparator` looks on PATH for the checkers that come with Lean
export PATH="$(lean --print-prefix)/bin:$PATH"

# then from an empty directory, with the two exports and a copy of
# comparator/formal-conjectures.json
lake comparator --config formal-conjectures.json \
  --challenge-from-export fc-challenge.export --solution-from-export fc-solution.export
```

`export-targets.txt` at the root is the same list of names for the first setup.

CI compiles `Challenge.lean` and the four Lean files here, the solution side against a
placeholder for `src/Main.lean`
([`comparator.yml`](../.github/workflows/comparator.yml)). It does not run Comparator.
