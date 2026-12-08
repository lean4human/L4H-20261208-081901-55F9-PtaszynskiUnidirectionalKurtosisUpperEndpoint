import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Bounds.Basic

open scoped BigOperators

/-- The power sum of the reciprocal forward rates. -/
noncomputable def PtaszynskiKurtosisUpper.inverseRateSum {n : ℕ}
    (k : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i, (k i)⁻¹ ^ j

/-- The fourth scaled winding-current cumulant divided by the second. -/
noncomputable def PtaszynskiKurtosisUpper.kurtosis {n : ℕ} (k : Fin n → ℝ) : ℝ :=
  let R := PtaszynskiKurtosisUpper.inverseRateSum k
  15 * R 2 ^ 2 / R 1 ^ 4 - 20 * R 3 / R 1 ^ 3 + 6 * R 4 / (R 1 ^ 2 * R 2)

/-- Strictness and the least upper bound for each finite cycle size. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ k : Fin n → ℝ, (∀ i, 0 < k i) → PtaszynskiKurtosisUpper.kurtosis k < 1) ∧
    IsLUB {s : ℝ | ∃ k : Fin n → ℝ, (∀ i, 0 < k i) ∧
      s = PtaszynskiKurtosisUpper.kurtosis k} 1
