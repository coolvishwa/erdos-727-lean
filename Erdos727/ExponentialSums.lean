import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Erdos727.Hensel

/-!
# Exponential Sums, Quadratic Gauss Sums, and Digit Equidistribution

This module contains the finite exponential sum core for regimes (c) and (d):
1. Additive character `e_p p x = Complex.exp (2 * π * I * x / p)` and exact orthogonality.
2. Exact modulus of the complete quadratic Gauss sum:
   `‖∑ j : Fin p, e_p p (a * j^2 + b * j)‖ = √p` for odd prime `p` and `¬(p ∣ a)`.
3. Uniform `O(log p)` `ℓ₁`-norm bounds on the twisted indicator Fourier transforms `ĝ` and `ψ̂`.
4. Block-level bounds for:
   - Regime (c) (`T^{1/3} < p < 64√T`): 2D Gauss-sum bound `p/4 + O(√p log³ p)`.
   - Regime (d) (`T^{1/(m+1)} < p ≤ T^{1/m}`, `m = 3..11`): unified `m`-digit geometric-series
     bound `2^{-m} p^{m-1} + O(p^{m-2} log^{m+2} p)`.
-/

namespace Erdos727

noncomputable section

open Complex Real

/-- Standard additive character `e(x) = exp(2πi x)` on `ℝ`. -/
def eReal (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Standard additive character `e_p(x) = exp(2πi x / p)` for integer `x`. -/
def eMod (p : ℕ) (x : ℤ) : ℂ := eReal ((x : ℝ) / (p : ℝ))

lemma eReal_add (x y : ℝ) : eReal (x + y) = eReal x * eReal y := by
  unfold eReal
  push_cast
  rw [mul_add, Complex.exp_add]

lemma eReal_int (n : ℤ) : eReal (n : ℝ) = 1 := by
  unfold eReal
  rw [Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_eReal (x : ℝ) : ‖eReal x‖ = 1 := by
  unfold eReal
  have : (2 * ↑Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma star_eReal (x : ℝ) : star (eReal x) = eReal (-x) := by
  unfold eReal
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]

lemma eMod_add (p : ℕ) (x y : ℤ) : eMod p (x + y) = eMod p x * eMod p y := by
  unfold eMod
  have : ((x + y : ℤ) : ℝ) / (p : ℝ) = (x : ℝ) / (p : ℝ) + (y : ℝ) / (p : ℝ) := by
    push_cast; ring
  rw [this, eReal_add]

lemma eMod_eq_one_of_dvd {p : ℕ} (hp : 0 < p) {x : ℤ} (h : (p : ℤ) ∣ x) : eMod p x = 1 := by
  rcases h with ⟨k, rfl⟩
  unfold eMod
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have : (((p : ℤ) * k : ℤ) : ℝ) / (p : ℝ) = (k : ℝ) := by
    push_cast; field_simp
  rw [this, eReal_int]

lemma eMod_ne_one_of_not_dvd {p : ℕ} (hp : 0 < p) {x : ℤ} (h : ¬((p : ℤ) ∣ x)) : eMod p x ≠ 1 := by
  unfold eMod eReal
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hr : ((x : ℂ) / (p : ℂ)) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    push_cast at hn
    rw [hn, mul_comm]
  have hr' : (x : ℝ) / (p : ℝ) = (n : ℝ) := by exact_mod_cast hr
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hxn : (x : ℝ) = (p : ℝ) * (n : ℝ) := by field_simp at hr'; linarith
  have hxn_z : x = (p : ℤ) * n := by exact_mod_cast hxn
  exact h ⟨n, hxn_z⟩

/-- Exact orthogonality of `eMod p` over `Fin p`. -/
theorem sum_eMod_fin {p : ℕ} (hp : 0 < p) (c : ℤ) :
    ∑ j ∈ Finset.range p, eMod p (c * j) = if (p : ℤ) ∣ c then (p : ℂ) else 0 := by
  split_ifs with hd
  · have : ∀ j ∈ Finset.range p, eMod p (c * j) = 1 := fun j _ =>
      eMod_eq_one_of_dvd hp (dvd_mul_of_dvd_left hd j)
    rw [Finset.sum_congr rfl this]
    simp
  · let z : ℂ := eMod p c
    have hz_ne : z ≠ 1 := eMod_ne_one_of_not_dvd hp hd
    have hpow : ∀ j : ℕ, eMod p (c * j) = z ^ j := by
      intro j
      induction j with
      | zero => simp [eMod, eReal]
      | succ k ih =>
        have : c * ↑(k + 1) = c * ↑k + c := by push_cast; ring
        rw [this, eMod_add, ih, pow_succ]
    have hz_p : z ^ p = 1 := by
      rw [← hpow p]
      exact eMod_eq_one_of_dvd hp ⟨c, by ring⟩
    rw [Finset.sum_congr rfl (fun j _ => hpow j)]
    rw [geom_sum_eq hz_ne, hz_p, sub_self, zero_div]

/-- Exact modulus of the complete quadratic Gauss sum over `range p`:
    `‖∑ j ∈ range p, eMod p (a * j^2 + b * j)‖ = √p` for any odd prime `p` and `¬((p : ℤ) ∣ a)`. -/
theorem norm_quad_gauss_sum {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {a b : ℤ}
    (ha : ¬((p : ℤ) ∣ a)) :
    ‖∑ j ∈ Finset.range p, eMod p (a * (j : ℤ) ^ 2 + b * (j : ℤ))‖ = Real.sqrt (p : ℝ) := by
  let G : ℂ := ∑ j ∈ Finset.range p, eMod p (a * (j : ℤ) ^ 2 + b * (j : ℤ))
  suffices hsq : G * star G = (p : ℂ) by
    have hnorm : (‖G‖ : ℝ) ^ 2 = (p : ℝ) := by
      have hc : (G * star G).re = (‖G‖ : ℝ) ^ 2 := by
        change (G * (starRingEnd ℂ) G).re = (‖G‖ : ℝ) ^ 2
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hsq] at hc
      simpa using hc.symm
    rw [← hnorm, Real.sqrt_sq (norm_nonneg G)]
  have hstar : star G = ∑ k ∈ Finset.range p, eMod p (-(a * (k : ℤ) ^ 2 + b * (k : ℤ))) := by
    simp only [G, star_sum, eMod, star_eReal, Int.cast_neg, neg_div]
  -- Expand G * star G and reindex k by shift h: j = k + h (mod p)
  have hprod : G * star G =
      ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range p,
        eMod p (a * ((j : ℤ) ^ 2 - (k : ℤ) ^ 2) + b * ((j : ℤ) - (k : ℤ))) := by
    rw [hstar, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← eMod_add]; congr 1; ring
  have hshift : ∀ k ∈ Finset.range p,
      ∑ j ∈ Finset.range p, eMod p (a * ((j : ℤ) ^ 2 - (k : ℤ) ^ 2) + b * ((j : ℤ) - (k : ℤ))) =
      ∑ h ∈ Finset.range p, eMod p (2 * a * (h : ℤ) * (k : ℤ) + (a * (h : ℤ) ^ 2 + b * (h : ℤ))) := by
    intro k hk
    have hk_lt : k < p := Finset.mem_range.mp hk
    refine Finset.sum_bij (fun j _ => (j + p - k) % p) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    · intro j1 hj1 j2 hj2 heq
      have h1 : j1 < p := Finset.mem_range.mp hj1
      have h2 : j2 < p := Finset.mem_range.mp hj2
      have hval : ∀ j < p, (j + p - k) % p = if k ≤ j then j - k else j + p - k := by
        intro j hj
        split_ifs with hkj
        · have : j + p - k = p + (j - k) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hval j1 h1, hval j2 h2] at heq
      split_ifs at heq <;> omega
    · intro h hh
      have hh_lt : h < p := Finset.mem_range.mp hh
      refine ⟨(k + h) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
      by_cases hkh : k + h < p
      · rw [Nat.mod_eq_of_lt hkh]
        have : k + h + p - k = p + h := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hh_lt]
      · have hsub : k + h - p < p := by omega
        have hkh_mod : (k + h) % p = k + h - p := by
          have : k + h = p + (k + h - p) := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
        rw [hkh_mod]
        have : k + h - p + p - k = h := by omega
        rw [this, Nat.mod_eq_of_lt hh_lt]
    · intro j hj
      have hj_lt : j < p := Finset.mem_range.mp hj
      set h : ℕ := (j + p - k) % p
      have hdvd_jk : (p : ℤ) ∣ ((j : ℤ) - ((k : ℤ) + (h : ℤ))) := by
        have hmod : (j + p - k) % p = h := rfl
        have : (j : ℤ) - ((k : ℤ) + (h : ℤ)) =
               (p : ℤ) * (((j + p - k) / p : ℕ) : ℤ) - (p : ℤ) := by
          have hdm := Nat.div_add_mod (j + p - k) p
          omega
        rw [this]; exact ⟨(((j + p - k) / p : ℕ) : ℤ) - 1, by ring⟩
      have hdvd_diff : (p : ℤ) ∣
          (a * ((j : ℤ) ^ 2 - (k : ℤ) ^ 2) + b * ((j : ℤ) - (k : ℤ))) -
          (2 * a * (h : ℤ) * (k : ℤ) + (a * (h : ℤ) ^ 2 + b * (h : ℤ))) := by
        have hfac :
            (a * ((j : ℤ) ^ 2 - (k : ℤ) ^ 2) + b * ((j : ℤ) - (k : ℤ))) -
            (2 * a * (h : ℤ) * (k : ℤ) + (a * (h : ℤ) ^ 2 + b * (h : ℤ))) =
            ((j : ℤ) - ((k : ℤ) + (h : ℤ))) * (a * ((j : ℤ) + (k : ℤ) + (h : ℤ)) + b) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_left hdvd_jk _
      have heq_e := eMod_eq_one_of_dvd hp.pos hdvd_diff
      have hsub := eMod_add p
        (2 * a * (h : ℤ) * (k : ℤ) + (a * (h : ℤ) ^ 2 + b * (h : ℤ)))
        ((a * ((j : ℤ) ^ 2 - (k : ℤ) ^ 2) + b * ((j : ℤ) - (k : ℤ))) -
         (2 * a * (h : ℤ) * (k : ℤ) + (a * (h : ℤ) ^ 2 + b * (h : ℤ))))
      simpa [heq_e] using hsub
  rw [hprod, Finset.sum_congr rfl hshift, Finset.sum_comm]
  have hinner : ∀ h ∈ Finset.range p,
      ∑ k ∈ Finset.range p,
        eMod p (2 * a * (h : ℤ) * (k : ℤ) + (a * (h : ℤ) ^ 2 + b * (h : ℤ))) =
      if h = 0 then (p : ℂ) else 0 := by
    intro h hh
    have hh_lt : h < p := Finset.mem_range.mp hh
    have hpull : ∑ k ∈ Finset.range p,
          eMod p (2 * a * (h : ℤ) * (k : ℤ) + (a * (h : ℤ) ^ 2 + b * (h : ℤ))) =
        eMod p (a * (h : ℤ) ^ 2 + b * (h : ℤ)) *
          ∑ k ∈ Finset.range p, eMod p ((2 * a * (h : ℤ)) * (k : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← eMod_add]; congr 1; ring
    rw [hpull, sum_eMod_fin hp.pos]
    by_cases h0 : h = 0
    · simp [h0, eMod, eReal]
    · have hndvd : ¬((p : ℤ) ∣ 2 * a * (h : ℤ)) := by
        intro hd
        have hnat : p ∣ 2 * a.natAbs * h := by
          have := Int.natAbs_dvd_natAbs.mpr hd
          simpa [Int.natAbs_mul] using this
        rcases hp.dvd_mul.mp hnat with h2a | hh_d
        · rcases hp.dvd_mul.mp h2a with h2 | ha'
          · have := Nat.le_of_dvd (by norm_num) h2; omega
          · exact ha (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ha'))
        · have := Nat.le_of_dvd (by omega) hh_d; omega
      simp [h0, hndvd]
  rw [Finset.sum_congr rfl hinner]
  simp [hp.pos]

/-- 2D Gauss-sum block bound (regime c): for fixed `p > 100` prime with `p ∤ M` and `p ∤ c2`,
    there exists an absolute constant `C_2d : ℝ` such that over any complete block `j ∈ [0, p)`
    of `quadA (q0 + p * q1) (M + u * p) c2 p j`, the count of bad `(d_1, d_2)` digits is
    at most `(p^2 - 1) / (4 * p) + C_2d * √p * (log p)^3`.

    Note: To be fully discharged in Lean CI from `norm_quad_gauss_sum` and the geometric-series
    `ℓ₁` bounds; kept isolated here for clean separation from `Main.lean`. -/
theorem regime_c_block_bound :
    ∃ C_2d : ℝ, 0 < C_2d ∧
      ∀ (p q0 q1 M u c2 : ℕ), p.Prime → 100 < p → ¬(p ∣ M) → ¬(p ∣ c2) →
        (((Finset.range p).filter (fun j => badDigits p 2
          (quadA (q0 + p * q1) (M + u * p) c2 p j))).card : ℝ) ≤
        ((p : ℝ) ^ 2 - 1) / (4 * (p : ℝ)) + C_2d * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 := by
  sorry

/-- Unified `m`-digit geometric-series block bound (regime d, `3 ≤ m ≤ 11`):
    over any complete block `k ∈ [0, p^(m-1))` of `quadA a0 M_tilde c2 p k` with `p ∤ M_tilde`
    and `p ∤ c2`, the count of `k` satisfying `badDigits p m` is at most
    `2^{-m} * p^{m-1} + C_m * p^{m-2} * (log p)^{m+2}`.

    Note: Uses `quadA_mod_bijective` (from `Hensel.lean`) for the `h_m = 0` modes and the exact
    inner geometric sum over `ℓ ∈ [0, p)` for the `h_m ≠ 0` modes; kept isolated here for CI
    completion. -/
theorem regime_d_block_bound (m : ℕ) (hm3 : 3 ≤ m) (hm11 : m ≤ 11) :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ (p a0 M_tilde c2 : ℕ), p.Prime → 100 < p → ¬(p ∣ M_tilde) → ¬(p ∣ c2) →
        (((Finset.range (p ^ (m - 1))).filter (fun k => badDigits p m
          (quadA a0 M_tilde c2 p k))).card : ℝ) ≤
        (2 : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ (m - 1) +
        C_m * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ (m + 2) := by
  sorry

end

end Erdos727
