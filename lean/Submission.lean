import PS.ClockCounterexample

/-- An actual global-survival critical value drops by a strict factor
when one edge is added to an infinite connected bounded-degree graph. -/
theorem pemantle_stacey_conjecture_5_3_counterexample :
    PS.ClockCounterexampleStatement.Counterexample :=
  PS.ClockCounterexample.pemantle_stacey_conjecture_5_3_counterexample

#print axioms pemantle_stacey_conjecture_5_3_counterexample

/-- The same gap under the equivalent any-finite-seed convention. -/
theorem pemantle_stacey_conjecture_5_3_counterexample_finite_seed :
    PS.ClockCounterexampleStatement.CounterexampleFor PS.ClockSeedTransport.finiteSeedThreshold :=
  PS.ClockCounterexample.pemantle_stacey_conjecture_5_3_counterexample_finite_seed

#print axioms pemantle_stacey_conjecture_5_3_counterexample_finite_seed
