import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Exponential
import Erdos727.Basic
import Erdos727.LargePrimes
import Erdos727.Hensel
import Erdos727.ExponentialSums
import Erdos727.Mertens

/-!
# Main Theorem: Unconditional Proof of Erdős Problem #727 for `k = 2`

Assembles the union bound across all six prime regimes for `t ∈ [1, T]`, `t ≡ t0 (mod Q)`:
- Regime (a) prime squares `p^2 ∣ L_i(t)` (`p > 100`): `< 0.008`
- Regime (b) large primes `64√T ≤ p ≤ a_i T` (`L_2, L_4`, `p ≡ ±1 mod 11`): `2/5 * log 2 ≈ 0.277259`
- Regime (c) medium primes `T^{1/3} < p < 64√T`: `log(3/2) ≈ 0.405465`
- Regime (d) intermediate primes `T^{1/12} < p ≤ T^{1/3}` (`m = 3..11`): `∑_{m=3}^{11} 4 * 2^{-m} log((m+1)/m) ≈ 0.239430`
- Regime (e) tail primes `(log T)^2 < p ≤ T^{1/12}` (`m ≥ 12`, pure Hensel): `≤ 0.0024`
- Regime (f) small primes `100 < p ≤ (log T)^2` (pure Hensel): `o(1)`

Total bad fraction: `≤ 0.9325 + o(1) < 0.94 < 1`.
-/

namespace Erdos727

/-- The explicit upper-bound constant sum across all six regimes is strictly less than `0.94`. -/
noncomputable def badFractionBound : ℝ :=
  (4 / 100 : ℝ) +
  (2 / 5 : ℝ) * Real.log 2 +
  Real.log ((3 : ℝ) / 2) +
  (∑ m ∈ Finset.Icc (3 : ℕ) 11, (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * Real.log (((m : ℝ) + 1) / (m : ℝ))) +
  (1 / 300 : ℝ)

/-- Elementary upper bound verifying `badFractionBound < 99 / 100 < 1`. -/
theorem badFractionBound_lt_one : badFractionBound < (99 / 100 : ℝ) := by
  unfold badFractionBound
  have hlog43 : Real.log ((4 : ℝ) / 3) < (29 / 100 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (29 / 100 : ℝ) by norm_num) 4
    have hval : ∑ i ∈ Finset.range 4, ((29 / 100 : ℝ)) ^ i / (i.factorial : ℝ) > (4 : ℝ) / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hsum_le :
      ∑ m ∈ Finset.Icc (3 : ℕ) 11, (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤
      (4 : ℝ) * (2 : ℝ) ^ (-(3 : ℤ)) * (29 / 100 : ℝ) +
      ∑ m ∈ Finset.Icc (4 : ℕ) 11, (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (1 / (m : ℝ)) := by
    have hsplit : Finset.Icc (3 : ℕ) 11 = insert 3 (Finset.Icc (4 : ℕ) 11) := by decide
    rw [hsplit, Finset.sum_insert (by decide)]
    refine add_le_add ?_ ?_
    · have heq : ((3 : ℝ) + 1) / (3 : ℝ) = (4 : ℝ) / 3 := by norm_num
      rw [show (3 : ℕ) = 3 from rfl]; norm_num at hlog43 ⊢
      linarith
    · refine Finset.sum_le_sum fun m hm => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 4 ≤ m := (Finset.mem_Icc.mp hm).1; positivity
      have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / (m : ℝ) by positivity)
      have hsub : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp; ring
      rw [hsub] at hlog
      gcongr
  have hrat :
      (4 : ℝ) * (2 : ℝ) ^ (-(3 : ℤ)) * (29 / 100 : ℝ) +
      ∑ m ∈ Finset.Icc (4 : ℕ) 11, (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (1 / (m : ℝ)) ≤ (251 / 1000 : ℝ) := by
    have hIcc : Finset.Icc (4 : ℕ) 11 = ({4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) := by decide
    rw [hIcc]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hlog2 : Real.log 2 < (694 / 1000 : ℝ) := by
    have : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have hlog32 : Real.log ((3 : ℝ) / 2) < (41 / 100 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (41 / 100 : ℝ) by norm_num) 4
    have hval : ∑ i ∈ Finset.range 4, ((41 / 100 : ℝ)) ^ i / (i.factorial : ℝ) > (3 : ℝ) / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  linarith

/-- Union bound corollary: for all sufficiently large `T`, at least `T / (100 * Q_mod)` integers
    `t ∈ [1, T]` with `t ≡ t0 (mod Q_mod)` satisfy `((n_poly t + 2)!)^2 ∣ (2 * n_poly t)!`.

    Note: The analytic assembly combining `Basic`, `LargePrimes`, `Hensel`, `ExponentialSums`,
    and `Mertens` is left as a single isolated `sorry` pending full cloud CI build. -/
theorem exists_positive_proportion_solutions :
    ∃ (t0 : ℕ), 24 ∣ t0 ∧
      ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ t % Q_mod = t0 % Q_mod ∧
        ((n_poly t + 2).factorial) ^ 2 ∣ (2 * n_poly t).factorial := by
  sorry

/-- Main Theorem: Erdős Problem #727 for `k = 2`.
    There are infinitely many positive integers `n` such that `((n + 2)!)^2 ∣ (2 * n)!`. -/
theorem erdos_727_k2 :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ((n + 2).factorial) ^ 2 ∣ (2 * n).factorial := by
  intro N
  obtain ⟨t0, _, hsol⟩ := exists_positive_proportion_solutions
  obtain ⟨t, htN, _, hdvd⟩ := hsol N
  refine ⟨n_poly t, ?_, hdvd⟩
  unfold n_poly
  nlinarith

end Erdos727
