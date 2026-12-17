# Lean formalization

[Submission.lean](../Submission.lean) exports:

- `pemantle_stacey_conjecture_5_3_counterexample`
- `pemantle_stacey_conjecture_5_3_counterexample_finite_seed`

[ClockCounterexampleStatement.lean](PS/ClockCounterexampleStatement.lean) defines the precise existential statement, including the adjacency biconditional, connectivity, degree bounds and strict global-survival gap. [ClockCounterexample.lean](PS/ClockCounterexample.lean) assembles the witness and both inequalities. [PS.lean](PS.lean) is the library entry point.

The original archive reported audits covering 1,875 library theorems and both public theorems, with only `propext`, `Classical.choice` and `Quot.sound` in the audited safe proof dependencies. Raw machine logs are not part of this release. The proof sources are unchanged; run the commands below to reproduce the checks in your own environment.

```sh
python3 tools/bootstrap.py
lake build
lake env lean --root=.. ../Submission.lean
# Expanded coverage and axiom audit:
bash verify.sh
```

The bootstrap script downloads checksum-pinned dependency archives. The extended audit requires Bash and writes its outputs to `.verification/`. The audit does not constitute a separate Lean implementation or review of the paper’s mathematical exposition.
