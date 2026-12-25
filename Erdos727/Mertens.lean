import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Classical Mertens Theorems (Isolated Analytic Inputs)

Mathlib4 v4.38.0-rc2 provides Chebyshev bounds (`Mathlib.NumberTheory.Chebyshev`),
non-vanishing of Dirichlet L-functions (`Mathlib.NumberTheory.LSeries.Nonvanishing`),
and Dirichlet's theorem on primes in arithmetic progressions
(`Mathlib.NumberTheory.LSeries.PrimesInAP`), but does not yet prove Mertens' second theorem
`∑_{p ≤ x} 1/p = log log x + M + o(1)` or its arithmetic-progression analogue.

We isolate the exact two asymptotic statements needed for our union bound in `Main.lean`:
1. `mertens_interval`: `∑_{T^α < p ≤ T^β} 1/p → log(β / α)` as `T → ∞`.
2. `mertens_ap_mod11`: for `a ∈ {1, 10}`, `∑_{64√T ≤ p ≤ 22T, p % 11 = a} 1/p → (1/10) log 2`
   as `T → ∞`.
-/

namespace Erdos727

noncomputable section

/-- Mertens' second theorem on power intervals `(T^α, T^β]`:
    for any `0 < α < β` and `ε > 0`, eventually `∑_{T^α < p ≤ T^β} 1/p ≤ log (β / α) + ε`. -/
theorem mertens_interval_le {α β ε : ℝ} (hα : 0 < α) (hαβ : α < β) (hε : 0 < ε) :
    ∃ T0 : ℝ, ∀ T : ℝ, T0 ≤ T →
      ∑ p ∈ (Finset.Ioc ⌊T ^ α⌋₊ ⌊T ^ β⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (β / α) + ε := by
  sorry

/-- Mertens' second theorem on `(T^{1/3}, 64√T]`:
    eventually `∑_{T^{1/3} < p ≤ 64√T} 1/p ≤ log (3 / 2) + ε`. -/
theorem mertens_regime_c_le {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℝ, ∀ T : ℝ, T0 ≤ T →
      ∑ p ∈ (Finset.Ioc ⌊T ^ ((1 : ℝ) / 3)⌋₊ ⌊64 * Real.sqrt T⌋₊).filter Nat.Prime,
        (1 / (p : ℝ)) ≤
      Real.log ((3 : ℝ) / 2) + ε := by
  sorry

/-- Mertens' theorem in arithmetic progressions mod `11`:
    for `a ∈ {1, 10}` and any `ε > 0`, eventually
    `∑_{64√T ≤ p ≤ 22T, p % 11 = a} 1/p ≤ (1 / 10) * log 2 + ε`. -/
theorem mertens_ap_mod11_le {a : ℕ} (ha : a = 1 ∨ a = 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℝ, ∀ T : ℝ, T0 ≤ T →
      ∑ p ∈ (Finset.Icc ⌈64 * Real.sqrt T⌉₊ ⌊22 * T⌋₊).filter (fun p => p.Prime ∧ p % 11 = a),
        (1 / (p : ℝ)) ≤
      (1 / 10 : ℝ) * Real.log 2 + ε := by
  sorry

/-- Tail sum bound for prime reciprocals squared: `∑_{p > 100, p ≤ N} 1/p^2 ≤ 0.002`
    (actually `≈ 0.001828`, so `4 * ∑_{p > 100} 1/p^2 ≤ 0.008`). -/
theorem sum_inv_prime_sq_gt_100_le (N : ℕ) :
    ∑ p ∈ (Finset.Ioc 100 N).filter Nat.Prime, (1 / ((p : ℝ) ^ 2)) ≤ (1 / 500 : ℝ) := by
  sorry

end

end Erdos727
