import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.ExponentialBounds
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

/-- Convenience helper: shifting an `eReal` argument by an integer leaves it unchanged. -/
lemma eReal_add_int (x : ℝ) (n : ℤ) : eReal (x + (n : ℝ)) = eReal x := by
  rw [eReal_add, eReal_int, mul_one]

/-- Convenience helper: `eMod p` depends only on the residue class modulo `p`. -/
lemma eMod_eq_of_dvd_sub {p : ℕ} (hp : 0 < p) {x y : ℤ} (h : (p : ℤ) ∣ x - y) :
    eMod p x = eMod p y := by
  have := eMod_add p y (x - y)
  have heq : y + (x - y) = x := by ring
  rw [heq, eMod_eq_one_of_dvd hp h, mul_one] at this
  exact this

/-- Exact modulus of `eReal θ - 1`. -/
lemma norm_eReal_sub_one (θ : ℝ) : ‖eReal θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have h1 : eReal θ - 1 = eReal (θ / 2) * (eReal (θ / 2) - eReal (-(θ / 2))) := by
    rw [mul_sub, ← eReal_add, ← eReal_add]
    have ha : θ / 2 + θ / 2 = θ := by ring
    have hb : θ / 2 + -(θ / 2) = 0 := by ring
    rw [ha, hb]
    simp [eReal]
  have h2 : eReal (θ / 2) - eReal (-(θ / 2)) = 2 * (Real.sin (Real.pi * θ) : ℂ) * Complex.I := by
    unfold eReal
    have ha : (2 * ↑Real.pi * Complex.I * ((θ / 2 : ℝ) : ℂ)) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : (2 * ↑Real.pi * Complex.I * ((-(θ / 2) : ℝ) : ℂ)) = ((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h1, norm_mul, norm_eReal, one_mul, h2, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- Geometric-series bound on `∑_{x < N} eReal (θ * x)` in terms of distance `|θ - k| ≤ 1/2`. -/
lemma norm_sum_eReal_le (N : ℕ) (θ : ℝ) (k : ℤ) (hu_pos : 0 < |θ - (k : ℝ)|)
    (hu_le : |θ - (k : ℝ)| ≤ 1 / 2) :
    ‖∑ x ∈ Finset.range N, eReal (θ * (x : ℝ))‖ ≤ 1 / (2 * |θ - (k : ℝ)|) := by
  set u : ℝ := θ - (k : ℝ)
  have hpow : ∀ x : ℕ, eReal (θ * (x : ℝ)) = (eReal u) ^ x := by
    intro x
    induction x with
    | zero => simp [eReal]
    | succ j ih =>
      have harg : θ * ((j + 1 : ℕ) : ℝ) = θ * (j : ℝ) + (u + (k : ℝ)) := by
        dsimp only [u]; push_cast; ring
      rw [harg, eReal_add, eReal_add_int, ih, pow_succ]
  rw [Finset.sum_congr rfl (fun x _ => hpow x)]
  have hsin_eq : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu] at hu_le ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]))
    · have hu' : u < 0 := lt_of_not_ge hu
      rw [abs_of_neg hu'] at hu_le ⊢
      rw [show Real.pi * (-u) = -(Real.pi * u) by ring, Real.sin_neg]
      exact abs_of_nonpos (by
        have hpos : 0 ≤ Real.sin (-(Real.pi * u)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos])
        rw [Real.sin_neg] at hpos; linarith)
  have hsin_lb : 2 * |u| ≤ Real.sin (Real.pi * |u|) := by
    have hjordan := Real.mul_le_sin (x := Real.pi * |u|) (by positivity)
      (by nlinarith [Real.pi_pos])
    have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hdenom : 2 * (2 * |u|) ≤ ‖eReal u - 1‖ := by
    rw [norm_eReal_sub_one, hsin_eq]; linarith
  have hdenom_pos : 0 < ‖eReal u - 1‖ := by linarith
  have hne : eReal u ≠ 1 := by
    intro heq; rw [heq, sub_self, norm_zero] at hdenom_pos; linarith
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖(eReal u) ^ N - 1‖ ≤ 2 := by
    calc ‖(eReal u) ^ N - 1‖ ≤ ‖(eReal u) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖eReal u‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_eReal, one_pow]; norm_num
  calc ‖(eReal u) ^ N - 1‖ / ‖eReal u - 1‖
      ≤ 2 / ‖eReal u - 1‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 2 / (2 * (2 * |u|)) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hdenom
    _ = 1 / (2 * |u|) := by field_simp

/-- Elementary harmonic sum upper bound: `∑_{s=1}^K 1/s ≤ 1 + log K` for `K ≥ 1`. -/
lemma harmonic_sum_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ s ∈ Finset.Icc 1 K, (1 : ℝ) / (s : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ k' =>
      set m : ℕ := k' + 1
      have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hpos_m : (0 : ℝ) < (m : ℝ) := by positivity
        have hpos_m1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
        rw [Real.log_div hpos_m.ne' hpos_m1.ne'] at hlog
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm1]

/-- For `p > 100`, `4 < log p`. -/
lemma four_lt_log_of_gt_100 {p : ℕ} (hp : 100 < p) : 4 < Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [Real.lt_log_iff_exp_lt hp_pos]
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
  rw [he4]
  have hpow : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := by
    exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hp_real : (100 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hnum : (2.72 : ℝ) ^ 4 < 100 := by norm_num
  linarith

/-- Uniform `ℓ₁` bound on the twisted interval Fourier transform:
    for odd `p > 100`, `L ≤ p`, and any `α : ℝ`,
    `∑ r ∈ range p, ‖(1 / p) * ∑ x ∈ range L, eReal (-((r : ℝ) + α) * x / p)‖ ≤ 2 * log p`. -/
lemma l1_norm_twisted_interval_le {p L : ℕ} (hp : 100 < p) (hodd : p % 2 = 1)
    (hL : L ≤ p) (α : ℝ) :
    ∑ r ∈ Finset.range p,
      ‖(1 / (p : ℂ)) * ∑ x ∈ Finset.range L, eReal (-(((r : ℝ) + α) * (x : ℝ)) / (p : ℝ))‖ ≤
    2 * Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  set n : ℤ := ⌊α⌋
  set β : ℝ := α - (n : ℝ)
  have hβ_nn : 0 ≤ β := by dsimp only [β, n]; linarith [Int.floor_le α]
  have hβ_lt : β < 1 := by dsimp only [β, n]; linarith [Int.lt_floor_add_one α]
  -- Define term function F(s) for s : ℝ
  let F : ℝ → ℝ := fun t =>
    ‖(1 / (p : ℂ)) * ∑ x ∈ Finset.range L, eReal (-(t * (x : ℝ)) / (p : ℝ))‖
  -- Trivial bound F(t) ≤ 1 for all t
  have hF_triv : ∀ t : ℝ, F t ≤ 1 := by
    intro t
    dsimp only [F]
    rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ x ∈ Finset.range L, eReal (-(t * (x : ℝ)) / (p : ℝ))‖ ≤ (L : ℝ) := by
      calc ‖∑ x ∈ Finset.range L, eReal (-(t * (x : ℝ)) / (p : ℝ))‖
          ≤ ∑ x ∈ Finset.range L, ‖eReal (-(t * (x : ℝ)) / (p : ℝ))‖ := norm_sum_le _ _
        _ = ∑ _x ∈ Finset.range L, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_eReal _
        _ = (L : ℝ) := by simp
    calc (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range L, eReal (-(t * (x : ℝ)) / (p : ℝ))‖
        ≤ (p : ℝ)⁻¹ * (L : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (p : ℝ)⁻¹ * (p : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hL) (by positivity)
      _ = 1 := inv_mul_cancel₀ hp_ne
  -- Reindex r ↦ s = ((r + n) % p).toNat
  have hreindex : ∑ r ∈ Finset.range p, F ((r : ℝ) + α) =
      ∑ s ∈ Finset.range p, F ((s : ℝ) + β) := by
    refine Finset.sum_bij (fun r _ => (((r : ℤ) + n) % (p : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro r _
      rw [Finset.mem_range]
      have hpz : (0 : ℤ) < (p : ℤ) := by omega
      have hnn := Int.emod_nonneg ((r : ℤ) + n) hpz.ne'
      have hlt := Int.emod_lt_of_pos ((r : ℤ) + n) hpz
      omega
    · intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_range] at hr1 hr2
      have hpz : (0 : ℤ) < (p : ℤ) := by omega
      have h1nn := Int.emod_nonneg ((r1 : ℤ) + n) hpz.ne'
      have h2nn := Int.emod_nonneg ((r2 : ℤ) + n) hpz.ne'
      have hmod : ((r1 : ℤ) + n) % (p : ℤ) = ((r2 : ℤ) + n) % (p : ℤ) := by omega
      have hdiv : (p : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) := by
        have hdm1 := Int.mul_ediv_add_emod ((r1 : ℤ) + n) (p : ℤ)
        have hdm2 := Int.mul_ediv_add_emod ((r2 : ℤ) + n) (p : ℤ)
        refine ⟨((r1 : ℤ) + n) / (p : ℤ) - ((r2 : ℤ) + n) / (p : ℤ), by linarith⟩
      rcases hdiv with ⟨q, hq⟩
      have : q = 0 := by nlinarith
      subst this; omega
    · intro s hs
      rw [Finset.mem_range] at hs
      have hpz : (0 : ℤ) < (p : ℤ) := by omega
      set r := (((s : ℤ) - n) % (p : ℤ)).toNat
      have hr_nn := Int.emod_nonneg ((s : ℤ) - n) hpz.ne'
      have hr_lt := Int.emod_lt_of_pos ((s : ℤ) - n) hpz
      refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
      have hr_cast : (r : ℤ) = ((s : ℤ) - n) % (p : ℤ) := Int.toNat_of_nonneg hr_nn
      have hmod : ((r : ℤ) + n) % (p : ℤ) = (s : ℤ) := by
        rw [hr_cast, Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have : (s : ℤ) - n + n = (s : ℤ) := by ring
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod]; omega
    · intro r _
      set s := (((r : ℤ) + n) % (p : ℤ)).toNat
      have hpz : (0 : ℤ) < (p : ℤ) := by omega
      have hnn := Int.emod_nonneg ((r : ℤ) + n) hpz.ne'
      have hs_cast : (s : ℤ) = ((r : ℤ) + n) % (p : ℤ) := Int.toNat_of_nonneg hnn
      set q : ℤ := ((r : ℤ) + n) / (p : ℤ)
      have hdm : (p : ℤ) * q + (s : ℤ) = (r : ℤ) + n := by
        rw [hs_cast]; exact Int.mul_ediv_add_emod ((r : ℤ) + n) (p : ℤ)
      have heq_sum : ∑ x ∈ Finset.range L, eReal (-(((r : ℝ) + α) * (x : ℝ)) / (p : ℝ)) =
          ∑ x ∈ Finset.range L, eReal (-(((s : ℝ) + β) * (x : ℝ)) / (p : ℝ)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have harg : -(((r : ℝ) + α) * (x : ℝ)) / (p : ℝ) =
            -(((s : ℝ) + β) * (x : ℝ)) / (p : ℝ) + ((-(q * (x : ℤ)) : ℤ) : ℝ) := by
          have hdm_r : (p : ℝ) * (q : ℝ) + (s : ℝ) = (r : ℝ) + (n : ℝ) := by exact_mod_cast hdm
          dsimp only [β]
          rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast]
          field_simp [hp_ne]
          nlinarith
        rw [harg, eReal_add_int]
      exact congrArg (fun z : ℂ => ‖(1 / (p : ℂ)) * z‖) heq_sum
  rw [hreindex]
  -- Partition range p into {0, (p-1)/2, p-1} ∪ Icc 1 ((p-3)/2) ∪ Icc ((p+1)/2) (p-2)
  set H : ℕ := (p - 3) / 2
  set mid : ℕ := (p - 1) / 2
  have hH_ge : 1 ≤ H := by omega
  have hpart : Finset.range p =
      ({0, mid, p - 1} : Finset ℕ) ∪ (Finset.Icc 1 H ∪ Finset.Icc (mid + 1) (p - 2)) := by
    ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint ({0, mid, p - 1} : Finset ℕ)
      (Finset.Icc 1 H ∪ Finset.Icc (mid + 1) (p - 2)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs1
    simp only [Finset.mem_union, Finset.mem_Icc] at hs2
    omega
  have hdisj2 : Disjoint (Finset.Icc 1 H) (Finset.Icc (mid + 1) (p - 2)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Icc] at hs1 hs2
    omega
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  -- Bound the 3 trivial terms by 3
  have htriv3 : ∑ s ∈ ({0, mid, p - 1} : Finset ℕ), F ((s : ℝ) + β) ≤ 3 := by
    calc ∑ s ∈ ({0, mid, p - 1} : Finset ℕ), F ((s : ℝ) + β)
        ≤ ∑ _s ∈ ({0, mid, p - 1} : Finset ℕ), (1 : ℝ) :=
          Finset.sum_le_sum fun s _ => hF_triv _
      _ = (({0, mid, p - 1} : Finset ℕ).card : ℝ) := by simp
      _ ≤ 3 := by
        have h1 := Finset.card_insert_le 0 ({mid, p - 1} : Finset ℕ)
        have h2 := Finset.card_insert_le mid ({p - 1} : Finset ℕ)
        simp only [Finset.card_singleton] at h2
        exact_mod_cast (show ({0, mid, p - 1} : Finset ℕ).card ≤ 3 by omega)
  -- Bound lower half Icc 1 H
  have hlow : ∑ s ∈ Finset.Icc 1 H, F ((s : ℝ) + β) ≤
      ∑ s ∈ Finset.Icc 1 H, (1 : ℝ) / (2 * (s : ℝ)) := by
    refine Finset.sum_le_sum fun s hs => ?_
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hsH⟩
    set θ : ℝ := -(((s : ℝ) + β) / (p : ℝ))
    have hθ_abs : |θ - (0 : ℤ)| = ((s : ℝ) + β) / (p : ℝ) := by
      simp only [θ, Int.cast_zero, sub_zero, abs_neg]
      exact abs_of_pos (by positivity)
    have hu_pos : 0 < |θ - (0 : ℤ)| := by rw [hθ_abs]; positivity
    have hu_le : |θ - (0 : ℤ)| ≤ 1 / 2 := by
      rw [hθ_abs, div_le_iff₀ hp_pos]
      have hs_real : (s : ℝ) ≤ ((p : ℝ) - 3) / 2 := by
        have hle : 2 * s + 3 ≤ p := by omega
        have hcast : (2 : ℝ) * (s : ℝ) + 3 ≤ (p : ℝ) := by exact_mod_cast hle
        linarith
      linarith
    have hgb := norm_sum_eReal_le L θ 0 hu_pos hu_le
    rw [hθ_abs] at hgb
    have hsum_eq : ∑ x ∈ Finset.range L, eReal (-(((s : ℝ) + β) * (x : ℝ)) / (p : ℝ)) =
        ∑ x ∈ Finset.range L, eReal (θ * (x : ℝ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [θ]; exact congrArg eReal (by ring)
    dsimp only [F]
    rw [hsum_eq, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have hsb_pos : (0 : ℝ) < (s : ℝ) + β := by positivity
    calc (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range L, eReal (θ * (x : ℝ))‖
        ≤ (p : ℝ)⁻¹ * (1 / (2 * (((s : ℝ) + β) / (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left hgb (by positivity)
      _ = 1 / (2 * ((s : ℝ) + β)) := by field_simp [hp_ne, hsb_pos.ne']
      _ ≤ 1 / (2 * (s : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  -- Bound upper half Icc (mid + 1) (p - 2)
  have hup : ∑ s ∈ Finset.Icc (mid + 1) (p - 2), F ((s : ℝ) + β) ≤
      ∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / (2 * (m : ℝ)) := by
    have hbij : ∑ s ∈ Finset.Icc (mid + 1) (p - 2), F ((s : ℝ) + β) =
        ∑ m ∈ Finset.Icc 1 H, F (((p - 1 - m : ℕ) : ℝ) + β) := by
      have hp_eq : p = 2 * mid + 1 := by omega
      have hH_eq : H = mid - 1 := by omega
      refine Finset.sum_bij (fun s _ => p - 1 - s) ?_ ?_ ?_ ?_
      · intro s hs; rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr (by omega)
      · intro s1 hs1 s2 hs2 heq
        rcases Finset.mem_Icc.mp hs1 with ⟨_, _⟩
        rcases Finset.mem_Icc.mp hs2 with ⟨_, _⟩
        omega
      · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        refine ⟨p - 1 - m, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro s hs; rcases Finset.mem_Icc.mp hs with ⟨_, hs2⟩
        exact congrArg (fun k : ℕ => F ((k : ℝ) + β)) (Nat.sub_sub_self (by omega : s ≤ p - 1)).symm
    rw [hbij]
    refine Finset.sum_le_sum fun m hm => ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmH⟩
    set s : ℕ := p - 1 - m
    set θ : ℝ := -(((s : ℝ) + β) / (p : ℝ))
    have hs_eq : (s : ℝ) = (p : ℝ) - 1 - (m : ℝ) := by
      have : s + 1 + m = p := by omega
      have : (s : ℝ) + 1 + (m : ℝ) = (p : ℝ) := by exact_mod_cast this
      linarith
    have hdiff : θ - ((-1 : ℤ) : ℝ) = ((m : ℝ) + (1 - β)) / (p : ℝ) := by
      dsimp only [θ]; rw [hs_eq]; push_cast; field_simp [hp_ne]; ring
    have hmb_pos : (0 : ℝ) < (m : ℝ) + (1 - β) :=
      add_pos (by positivity) (by linarith)
    have hθ_abs : |θ - ((-1 : ℤ) : ℝ)| = ((m : ℝ) + (1 - β)) / (p : ℝ) := by
      rw [hdiff]; exact abs_of_pos (div_pos hmb_pos hp_pos)
    have hu_pos : 0 < |θ - ((-1 : ℤ) : ℝ)| := by
      rw [hθ_abs]; exact div_pos hmb_pos hp_pos
    have hu_le : |θ - ((-1 : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [hθ_abs, div_le_iff₀ hp_pos]
      have hm_real : (m : ℝ) ≤ ((p : ℝ) - 3) / 2 := by
        have hle : 2 * m + 3 ≤ p := by omega
        have hcast : (2 : ℝ) * (m : ℝ) + 3 ≤ (p : ℝ) := by exact_mod_cast hle
        linarith
      linarith
    have hgb := norm_sum_eReal_le L θ (-1) hu_pos hu_le
    rw [hθ_abs] at hgb
    have hsum_eq : ∑ x ∈ Finset.range L, eReal (-(((s : ℝ) + β) * (x : ℝ)) / (p : ℝ)) =
        ∑ x ∈ Finset.range L, eReal (θ * (x : ℝ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [θ]; exact congrArg eReal (by ring)
    dsimp only [F]
    rw [hsum_eq, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    calc (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range L, eReal (θ * (x : ℝ))‖
        ≤ (p : ℝ)⁻¹ * (1 / (2 * (((m : ℝ) + (1 - β)) / (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left hgb (by positivity)
      _ = 1 / (2 * ((m : ℝ) + (1 - β))) := by field_simp [hp_ne, hmb_pos.ne']
      _ ≤ 1 / (2 * (m : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hcombine : ∑ s ∈ Finset.Icc 1 H, (1 : ℝ) / (2 * (s : ℝ)) +
      ∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / (2 * (m : ℝ)) =
      ∑ s ∈ Finset.Icc 1 H, (1 : ℝ) / (s : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hharm := harmonic_sum_le hH_ge
  have hlogH : Real.log (H : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show H ≤ p by omega))
  have h4 := four_lt_log_of_gt_100 hp
  linarith

/-- Discrete Fourier inversion on `Finset.range p`. -/
lemma fourier_inversion_range {p : ℕ} (hp : 0 < p) (f : ℕ → ℂ) {x : ℕ} (hx : x < p) :
    f x = ∑ r ∈ Finset.range p,
      ((1 / (p : ℂ)) * ∑ y ∈ Finset.range p, f y * eMod p (-(r : ℤ) * (y : ℤ))) *
      eMod p ((r : ℤ) * (x : ℤ)) := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : ∑ r ∈ Finset.range p,
        ((1 / (p : ℂ)) * ∑ y ∈ Finset.range p, f y * eMod p (-(r : ℤ) * (y : ℤ))) *
        eMod p ((r : ℤ) * (x : ℤ)) =
      (1 / (p : ℂ)) * ∑ y ∈ Finset.range p, f y *
        ∑ r ∈ Finset.range p, eMod p (((x : ℤ) - (y : ℤ)) * (r : ℤ)) := by
    calc ∑ r ∈ Finset.range p,
            ((1 / (p : ℂ)) * ∑ y ∈ Finset.range p, f y * eMod p (-(r : ℤ) * (y : ℤ))) *
            eMod p ((r : ℤ) * (x : ℤ))
        = ∑ r ∈ Finset.range p, (1 / (p : ℂ)) *
            ∑ y ∈ Finset.range p, f y * eMod p (((x : ℤ) - (y : ℤ)) * (r : ℤ)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          refine congrArg ((1 / (p : ℂ)) * ·) ?_
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_assoc, ← eMod_add]
          exact congrArg (fun t : ℤ => f y * eMod p t) (by ring)
      _ = (1 / (p : ℂ)) * ∑ r ∈ Finset.range p,
            ∑ y ∈ Finset.range p, f y * eMod p (((x : ℤ) - (y : ℤ)) * (r : ℤ)) := by
          rw [← Finset.mul_sum]
      _ = (1 / (p : ℂ)) * ∑ y ∈ Finset.range p,
            ∑ r ∈ Finset.range p, f y * eMod p (((x : ℤ) - (y : ℤ)) * (r : ℤ)) := by
          rw [Finset.sum_comm]
      _ = (1 / (p : ℂ)) * ∑ y ∈ Finset.range p, f y *
            ∑ r ∈ Finset.range p, eMod p (((x : ℤ) - (y : ℤ)) * (r : ℤ)) := by
          refine congrArg ((1 / (p : ℂ)) * ·) ?_
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
  rw [h1]
  have hinner : ∀ y ∈ Finset.range p,
      f y * ∑ r ∈ Finset.range p, eMod p (((x : ℤ) - (y : ℤ)) * (r : ℤ)) =
      if y = x then f x * (p : ℂ) else 0 := by
    intro y hy
    have hy_lt : y < p := Finset.mem_range.mp hy
    rw [sum_eMod_fin hp]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hndvd : ¬((p : ℤ) ∣ ((x : ℤ) - (y : ℤ))) := by
        rintro ⟨k, hk⟩
        have : k = 0 := by nlinarith
        subst this; omega
      simp [hyx, hndvd]
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_range.mpr hx, ↓reduceIte, one_div]
  rw [mul_comm (f x), ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]

/-- Reindexing a sum over `range p` by an invertible affine map `j ↦ (b + a * j) % p`. -/
lemma sum_affine_mod_eq {α : Type*} [AddCommMonoid α] {p : ℕ} (hp : p.Prime)
    {a b : ℕ} (ha : ¬(p ∣ a)) (f : ℕ → α) :
    ∑ j ∈ Finset.range p, f ((b + a * j) % p) = ∑ y ∈ Finset.range p, f y := by
  have hbij := quadA_mod_bijective (p := p) (a0 := b) (M := a) (c2 := 0) (m := 1) hp ha
  refine Finset.sum_bij (fun j _ => (b + a * j) % p) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  · intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_range] at hj1 hj2
    let k1 : Fin (p ^ 1) := ⟨j1, by simpa using hj1⟩
    let k2 : Fin (p ^ 1) := ⟨j2, by simpa using hj2⟩
    have hfin : (⟨quadA b a 0 p k1.val % p ^ 1, Nat.mod_lt _ (pow_pos hp.pos 1)⟩ : Fin (p ^ 1)) =
        ⟨quadA b a 0 p k2.val % p ^ 1, Nat.mod_lt _ (pow_pos hp.pos 1)⟩ := by
      apply Fin.ext; simpa [k1, k2, quadA] using heq
    exact congrArg Fin.val (hbij.1 hfin)
  · intro y hy
    rw [Finset.mem_range] at hy
    obtain ⟨k, hk⟩ := hbij.2 ⟨y, by simpa using hy⟩
    refine ⟨k.val, Finset.mem_range.mpr (by simpa using k.isLt), ?_⟩
    have := congrArg Fin.val hk
    simpa [quadA] using this
  · intro _ _; rfl

/-- Splitting a sum over `range (a * b)` into `j ∈ range a`, `ℓ ∈ range b` with `k = j + a * ℓ`. -/
lemma sum_range_mul_decomp {α : Type*} [AddCommMonoid α] {a b : ℕ} (ha : 0 < a) (f : ℕ → α) :
    ∑ k ∈ Finset.range (a * b), f k =
    ∑ j ∈ Finset.range a, ∑ ℓ ∈ Finset.range b, f (j + a * ℓ) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun k _ => (k % a, k / a)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.mod_lt k ha, Nat.div_lt_of_lt_mul hk⟩
  · intro k1 _ k2 _ heq
    simp only [Prod.mk.injEq] at heq
    have h1 := Nat.div_add_mod k1 a
    have h2 := Nat.div_add_mod k2 a
    rw [← h1, ← h2, heq.1, heq.2]
  · intro ⟨j, ℓ⟩ hjl
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjl
    refine ⟨j + a * ℓ, Finset.mem_range.mpr ?_, ?_⟩
    · calc j + a * ℓ < a + a * ℓ := by omega
        _ = a * (ℓ + 1) := by ring
        _ ≤ a * b := Nat.mul_le_mul_left a (by omega)
    · ext
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjl.1]
      · rw [Nat.add_mul_div_left j ℓ ha, Nat.div_eq_of_lt hjl.1, zero_add]
  · intro k _
    exact congrArg f (by dsimp only; rw [add_comm]; exact (Nat.div_add_mod k a).symm)

/-- Elementary inequality: `(1 + x)^k ≤ 1 + 2 * k * x` for `k ≤ 10` and `0 ≤ x ≤ 1/100`. -/
lemma one_add_pow_le_linear {k : ℕ} (hk : k ≤ 10) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 100) :
    (1 + x) ^ k ≤ 1 + 2 * (k : ℝ) * x := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ 10 := by omega
    have hstep := ih hm
    have hm_r : (m : ℝ) ≤ 9 := by exact_mod_cast (show m ≤ 9 by omega)
    calc (1 + x) ^ (m + 1) = (1 + x) ^ m * (1 + x) := by rw [pow_succ]
      _ ≤ (1 + 2 * (m : ℝ) * x) * (1 + x) := mul_le_mul_of_nonneg_right hstep (by linarith)
      _ ≤ 1 + 2 * ((m + 1 : ℕ) : ℝ) * x := by
          rw [Nat.cast_add, Nat.cast_one]
          nlinarith [mul_nonneg hx0 (by nlinarith : (0 : ℝ) ≤ 1 - 2 * (m : ℝ) * x)]

/-- 2D Gauss-sum block bound (regime c): for fixed `p > 100` prime with `p ∤ M` and `p ∤ c2`,
    there exists an absolute constant `C_2d : ℝ` such that over any complete block `j ∈ [0, p)`
    of `quadA (q0 + p * q1) (M + u * p) c2 p j`, the count of bad `(d_1, d_2)` digits is
    at most `(p^2 - 1) / (4 * p) + C_2d * √p * (log p)^3`. -/
theorem regime_c_block_bound :
    ∃ C_2d : ℝ, 0 < C_2d ∧
      ∀ (p q0 q1 M u c2 : ℕ), p.Prime → 100 < p → ¬(p ∣ M) → ¬(p ∣ c2) →
        (((Finset.range p).filter (fun j => badDigits p 2
          (quadA (q0 + p * q1) (M + u * p) c2 p j))).card : ℝ) ≤
        ((p : ℝ) ^ 2 - 1) / (4 * (p : ℝ)) + C_2d * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 := by
  refine ⟨8, by norm_num, ?_⟩
  intro p q0 q1 M u c2 hp hp100 hM hc2
  have hp_pos : 0 < p := hp.pos
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_rne : (p : ℝ) ≠ 0 := hp_rpos.ne'
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; omega
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith [four_lt_log_of_gt_100 hp100]
  set A : ℕ → ℕ := fun j => quadA (q0 + p * q1) (M + u * p) c2 p j
  set d1 : ℕ → ℕ := fun j => A j % p
  set d2 : ℕ → ℕ := fun j => (A j / p) % p
  have hA_eq : ∀ j, A j = (q0 + M * j) + p * (q1 + u * j + c2 * j ^ 2) := by
    intro j; dsimp only [A, quadA]; ring
  have hd1_eq : ∀ j, d1 j = (q0 + M * j) % p := by
    intro j; dsimp only [d1]; rw [hA_eq, Nat.add_mul_mod_self_left]
  have hAdiv_eq : ∀ j, A j / p = (q0 + M * j) / p + (q1 + u * j + c2 * j ^ 2) := by
    intro j; dsimp only [A, quadA]
    rw [show q0 + p * q1 + (M + u * p) * j + c2 * p * j ^ 2 =
        (q0 + M * j) + p * (q1 + u * j + c2 * j ^ 2) by ring]
    exact Nat.add_mul_div_left _ _ hp_pos
  have hbad_iff : ∀ j, badDigits p 2 (A j) ↔ d1 j < (p - 1) / 2 ∧ d2 j < (p + 1) / 2 := by
    intro j
    unfold badDigits
    have hIco : Finset.Ico 1 2 = {1} := by decide
    simp [hIco, d1, d2]
  let ind1 : ℕ → ℂ := fun d => if d < (p - 1) / 2 then 1 else 0
  let ind2 : ℕ → ℂ := fun d => if d < (p + 1) / 2 then 1 else 0
  let ind2_hat : ℕ → ℂ := fun h =>
    (1 / (p : ℂ)) * ∑ y ∈ Finset.range p, ind2 y * eMod p (-(h : ℤ) * (y : ℤ))
  have hcard_c : (((Finset.range p).filter (fun j => badDigits p 2 (A j))).card : ℂ) =
      ∑ j ∈ Finset.range p, ind1 (d1 j) * ind2 (d2 j) := by
    have hfilt : ∀ j, (if badDigits p 2 (A j) then (1 : ℂ) else 0) = ind1 (d1 j) * ind2 (d2 j) := by
      intro j; dsimp only [ind1, ind2]; simp only [hbad_iff]
      by_cases h1 : d1 j < (p - 1) / 2 <;> by_cases h2 : d2 j < (p + 1) / 2 <;> simp [h1, h2]
    calc (((Finset.range p).filter (fun j => badDigits p 2 (A j))).card : ℂ)
        = ∑ j ∈ Finset.range p, (if badDigits p 2 (A j) then (1 : ℂ) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ j ∈ Finset.range p, ind1 (d1 j) * ind2 (d2 j) := Finset.sum_congr rfl fun j _ => hfilt j
  -- Expand ind2 (d2 j) by Fourier inversion
  have hexpand : ∑ j ∈ Finset.range p, ind1 (d1 j) * ind2 (d2 j) =
      ind2_hat 0 * ∑ j ∈ Finset.range p, ind1 (d1 j) +
      ∑ h ∈ Finset.Ico 1 p, ind2_hat h *
        ∑ j ∈ Finset.range p, ind1 (d1 j) * eMod p ((h : ℤ) * (d2 j : ℤ)) := by
    have hsub : ∀ j, ind1 (d1 j) * ind2 (d2 j) =
        ∑ h ∈ Finset.range p, ind2_hat h * (ind1 (d1 j) * eMod p ((h : ℤ) * (d2 j : ℤ))) := by
      intro j
      rw [fourier_inversion_range hp_pos ind2 (Nat.mod_lt _ hp_pos), Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [ind2_hat]; ring
    rw [Finset.sum_congr rfl (fun j _ => hsub j), Finset.sum_comm]
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    congr 1
    · rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [eMod, eReal]
    · refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum ..).symm
  -- Evaluate h = 0 main term
  have hmain_eq : ind2_hat 0 * ∑ j ∈ Finset.range p, ind1 (d1 j) =
      ((((p : ℝ) ^ 2 - 1) / (4 * (p : ℝ))) : ℝ) := by
    have hsum1 : ∑ j ∈ Finset.range p, ind1 (d1 j) = (((p - 1) / 2 : ℕ) : ℂ) := by
      rw [Finset.sum_congr rfl (fun j _ => show ind1 (d1 j) = ind1 ((q0 + M * j) % p) by rw [hd1_eq])]
      rw [sum_affine_mod_eq hp hM ind1]
      dsimp only [ind1]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (Finset.range p).filter (fun d => d < (p - 1) / 2) = Finset.range ((p - 1) / 2) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    have hhat0 : ind2_hat 0 = (((p + 1) / 2 : ℕ) : ℂ) / (p : ℂ) := by
      dsimp only [ind2_hat]
      have hsum2 : ∑ y ∈ Finset.range p, ind2 y * eMod p (-((0 : ℕ) : ℤ) * (y : ℤ)) =
          (((p + 1) / 2 : ℕ) : ℂ) := by
        have : ∀ y, ind2 y * eMod p (-((0 : ℕ) : ℤ) * (y : ℤ)) = ind2 y := by
          intro y; simp [eMod, eReal]
        rw [Finset.sum_congr rfl (fun y _ => this y)]
        dsimp only [ind2]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hfilt : (Finset.range p).filter (fun d => d < (p + 1) / 2) = Finset.range ((p + 1) / 2) := by
          ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, Finset.card_range]
      rw [hsum2]; ring
    rw [hhat0, hsum1]
    have hm1 : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
      have hnat : 2 * ((p - 1) / 2) = p - 1 := by omega
      have hcast : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, hnat]
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hcast
      linarith
    have hm2 : (((p + 1) / 2 : ℕ) : ℝ) = ((p : ℝ) + 1) / 2 := by
      have hnat : 2 * ((p + 1) / 2) = p + 1 := by omega
      have hcast : (2 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, hnat]
      rw [Nat.cast_add, Nat.cast_one] at hcast
      linarith
    have hreal : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) =
        ((p : ℝ) ^ 2 - 1) / (4 * (p : ℝ)) := by
      rw [hm1, hm2]; field_simp [hp_rne]; ring
    rw [← hreal]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  -- Bound ∑_{h ∈ Ico 1 p} ‖ind2_hat h‖ ≤ 2 * log p
  have hL1_ind2 : ∑ h ∈ Finset.Ico 1 p, ‖ind2_hat h‖ ≤ 2 * Real.log (p : ℝ) := by
    have hle : ∑ h ∈ Finset.Ico 1 p, ‖ind2_hat h‖ ≤ ∑ h ∈ Finset.range p, ‖ind2_hat h‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => by
        rw [Finset.mem_range]; exact (Finset.mem_Ico.mp hh).2) (fun _ _ _ => norm_nonneg _)
    have hrewrite : ∀ h, ind2_hat h =
        (1 / (p : ℂ)) * ∑ y ∈ Finset.range ((p + 1) / 2),
          eReal (-(((h : ℝ) + 0) * (y : ℝ)) / (p : ℝ)) := by
      intro h; dsimp only [ind2_hat, ind2]
      have hsub : Finset.range ((p + 1) / 2) ⊆ Finset.range p := by
        intro y hy; rw [Finset.mem_range] at hy ⊢; omega
      rw [← Finset.sum_subset hsub]
      · refine congrArg (fun z : ℂ => (1 / (p : ℂ)) * z) ?_
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_lt : y < (p + 1) / 2 := Finset.mem_range.mp hy
        simp only [hy_lt, ↓reduceIte, one_mul, eMod]
        refine congrArg eReal ?_
        rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]; ring
      · intro y _ hy
        have hge : ¬(y < (p + 1) / 2) := fun hlt => hy (Finset.mem_range.mpr hlt)
        simp [hge]
    refine hle.trans ?_
    rw [Finset.sum_congr rfl (fun h _ => congrArg norm (hrewrite h))]
    exact l1_norm_twisted_interval_le hp100 hp_odd (by omega) 0
  -- Bound each mode h ∈ Ico 1 p by 4 * √p * (log p)^2
  have hmode : ∀ h ∈ Finset.Ico 1 p,
      ‖∑ j ∈ Finset.range p, ind1 (d1 j) * eMod p ((h : ℤ) * (d2 j : ℤ))‖ ≤
      4 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by
    intro h hh
    rcases Finset.mem_Ico.mp hh with ⟨hh1, hhp⟩
    have hnotdvd_h : ¬(p ∣ h) := fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    let g : ℕ → ℂ := fun d => ind1 d * eReal (-((h : ℝ) * (d : ℝ)) / ((p : ℝ) ^ 2))
    let g_hat : ℕ → ℂ := fun r =>
      (1 / (p : ℂ)) * ∑ y ∈ Finset.range p, g y * eMod p (-(r : ℤ) * (y : ℤ))
    let ψ : ℕ → ℂ := fun j => eReal ((h : ℝ) * (M : ℝ) * (j : ℝ) / ((p : ℝ) ^ 2))
    let ψ_hat : ℕ → ℂ := fun s =>
      (1 / (p : ℂ)) * ∑ y ∈ Finset.range p, ψ y * eMod p (-(s : ℤ) * (y : ℤ))
    -- Factor eMod p (h * d2 j) using carry identity
    have hfac : ∀ j ∈ Finset.range p,
        ind1 (d1 j) * eMod p ((h : ℤ) * (d2 j : ℤ)) =
        eReal ((h : ℝ) * (q0 : ℝ) / ((p : ℝ) ^ 2)) *
          (eMod p ((h : ℤ) * ((c2 : ℤ) * (j : ℤ) ^ 2 + (u : ℤ) * (j : ℤ) + (q1 : ℤ))) *
            g (d1 j) * ψ j) := by
      intro j _
      have hdvd_d2 : (p : ℤ) ∣ ((h : ℤ) * ((A j / p : ℕ) : ℤ) - (h : ℤ) * (d2 j : ℤ)) := by
        have hdm := Nat.div_add_mod (A j / p) p
        have hd2_nat : d2 j = (A j / p) % p := rfl
        have hz : ((A j / p : ℕ) : ℤ) - (d2 j : ℤ) = (p : ℤ) * ((A j / p / p : ℕ) : ℤ) := by
          rw [hd2_nat]; omega
        refine ⟨(h : ℤ) * ((A j / p / p : ℕ) : ℤ), ?_⟩
        rw [← mul_sub, hz]; ring
      have he_d2 : eMod p ((h : ℤ) * (d2 j : ℤ)) = eMod p ((h : ℤ) * ((A j / p : ℕ) : ℤ)) :=
        (eMod_eq_of_dvd_sub hp_pos hdvd_d2).symm
      rw [he_d2]
      have hdm_q : (p : ℝ) * (((q0 + M * j) / p : ℕ) : ℝ) + (d1 j : ℝ) = (q0 : ℝ) + (M : ℝ) * (j : ℝ) := by
        rw [hd1_eq]
        exact_mod_cast Nat.div_add_mod (q0 + M * j) p
      have hAdiv_r : ((A j / p : ℕ) : ℝ) =
          (((q0 + M * j) / p : ℕ) : ℝ) + ((q1 : ℝ) + (u : ℝ) * (j : ℝ) + (c2 : ℝ) * (j : ℝ) ^ 2) := by
        rw [hAdiv_eq]; push_cast; ring
      have harg : (((h : ℤ) * ((A j / p : ℕ) : ℤ) : ℤ) : ℝ) / (p : ℝ) =
          (h : ℝ) * (q0 : ℝ) / ((p : ℝ) ^ 2) +
          (((h : ℤ) * ((c2 : ℤ) * (j : ℤ) ^ 2 + (u : ℤ) * (j : ℤ) + (q1 : ℤ)) : ℤ) : ℝ) / (p : ℝ) +
          -((h : ℝ) * (d1 j : ℝ)) / ((p : ℝ) ^ 2) +
          (h : ℝ) * (M : ℝ) * (j : ℝ) / ((p : ℝ) ^ 2) := by
        simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast]
        rw [hAdiv_r]
        field_simp [hp_rne]
        nlinarith
      dsimp only [g, ψ, eMod]
      rw [harg, eReal_add, eReal_add, eReal_add]
      ring
    -- Expand g (d1 j) and ψ j
    have hsum_eq : ∑ j ∈ Finset.range p, ind1 (d1 j) * eMod p ((h : ℤ) * (d2 j : ℤ)) =
        eReal ((h : ℝ) * (q0 : ℝ) / ((p : ℝ) ^ 2)) *
          ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p,
            g_hat r * ψ_hat s * eMod p ((h : ℤ) * (q1 : ℤ) + (r : ℤ) * (q0 : ℤ)) *
              ∑ j ∈ Finset.range p,
                eMod p (((h : ℤ) * (c2 : ℤ)) * (j : ℤ) ^ 2 +
                  ((h : ℤ) * (u : ℤ) + (r : ℤ) * (M : ℤ) + (s : ℤ)) * (j : ℤ)) := by
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
      congr 1
      have hterm : ∀ j ∈ Finset.range p,
          eMod p ((h : ℤ) * ((c2 : ℤ) * (j : ℤ) ^ 2 + (u : ℤ) * (j : ℤ) + (q1 : ℤ))) *
            g (d1 j) * ψ j =
          ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p,
            g_hat r * ψ_hat s * eMod p ((h : ℤ) * (q1 : ℤ) + (r : ℤ) * (q0 : ℤ)) *
              eMod p (((h : ℤ) * (c2 : ℤ)) * (j : ℤ) ^ 2 +
                ((h : ℤ) * (u : ℤ) + (r : ℤ) * (M : ℤ) + (s : ℤ)) * (j : ℤ)) := by
        intro j hj
        have hj_lt : j < p := Finset.mem_range.mp hj
        rw [fourier_inversion_range hp_pos g (Nat.mod_lt _ hp_pos),
            fourier_inversion_range hp_pos ψ hj_lt]
        rw [show ∀ (a : ℂ) (F G : ℕ → ℂ),
            a * (∑ r ∈ Finset.range p, F r) * (∑ s ∈ Finset.range p, G s) =
            ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p, a * F r * G s from by
          intro a F G
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        have he_d1 : eMod p ((r : ℤ) * (d1 j : ℤ)) =
            eMod p ((r : ℤ) * ((q0 : ℤ) + (M : ℤ) * (j : ℤ))) := by
          apply eMod_eq_of_dvd_sub hp_pos
          have hdm := Nat.div_add_mod (q0 + M * j) p
          have hz : (d1 j : ℤ) - ((q0 : ℤ) + (M : ℤ) * (j : ℤ)) =
              -(p : ℤ) * (((q0 + M * j) / p : ℕ) : ℤ) := by
            have hdm_z : (p : ℤ) * (((q0 + M * j) / p : ℕ) : ℤ) + (((q0 + M * j) % p : ℕ) : ℤ) =
                (q0 : ℤ) + (M : ℤ) * (j : ℤ) := by exact_mod_cast hdm
            rw [hd1_eq]; linarith
          refine ⟨-(r : ℤ) * (((q0 + M * j) / p : ℕ) : ℤ), ?_⟩
          rw [← mul_sub, hz]; ring
        rw [he_d1]
        have hcomb :
            eMod p ((h : ℤ) * ((c2 : ℤ) * (j : ℤ) ^ 2 + (u : ℤ) * (j : ℤ) + (q1 : ℤ))) *
              eMod p ((r : ℤ) * ((q0 : ℤ) + (M : ℤ) * (j : ℤ))) *
              eMod p ((s : ℤ) * (j : ℤ)) =
            eMod p ((h : ℤ) * (q1 : ℤ) + (r : ℤ) * (q0 : ℤ)) *
              eMod p (((h : ℤ) * (c2 : ℤ)) * (j : ℤ) ^ 2 +
                ((h : ℤ) * (u : ℤ) + (r : ℤ) * (M : ℤ) + (s : ℤ)) * (j : ℤ)) := by
          rw [← eMod_add, ← eMod_add, ← eMod_add]; congr 1; ring
        calc eMod p ((h : ℤ) * ((c2 : ℤ) * (j : ℤ) ^ 2 + (u : ℤ) * (j : ℤ) + (q1 : ℤ))) *
                (g_hat r * eMod p ((r : ℤ) * ((q0 : ℤ) + (M : ℤ) * (j : ℤ)))) *
                (ψ_hat s * eMod p ((s : ℤ) * (j : ℤ)))
            = g_hat r * ψ_hat s *
                (eMod p ((h : ℤ) * ((c2 : ℤ) * (j : ℤ) ^ 2 + (u : ℤ) * (j : ℤ) + (q1 : ℤ))) *
                  eMod p ((r : ℤ) * ((q0 : ℤ) + (M : ℤ) * (j : ℤ))) *
                  eMod p ((s : ℤ) * (j : ℤ))) := by ring
          _ = g_hat r * ψ_hat s *
                (eMod p ((h : ℤ) * (q1 : ℤ) + (r : ℤ) * (q0 : ℤ)) *
                  eMod p (((h : ℤ) * (c2 : ℤ)) * (j : ℤ) ^ 2 +
                    ((h : ℤ) * (u : ℤ) + (r : ℤ) * (M : ℤ) + (s : ℤ)) * (j : ℤ))) := by rw [hcomb]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
    -- Apply triangle inequality + norm_quad_gauss_sum
    have hndvd_hc2 : ¬((p : ℤ) ∣ ((h : ℤ) * (c2 : ℤ))) := by
      intro hd
      have hnat : p ∣ h * c2 := by exact_mod_cast hd
      rcases hp.dvd_mul.mp hnat with hh_d | hc2_d
      · exact hnotdvd_h hh_d
      · exact hc2 hc2_d
    have htri : ‖∑ j ∈ Finset.range p, ind1 (d1 j) * eMod p ((h : ℤ) * (d2 j : ℤ))‖ ≤
        (∑ r ∈ Finset.range p, ‖g_hat r‖) * (∑ s ∈ Finset.range p, ‖ψ_hat s‖) *
          Real.sqrt (p : ℝ) := by
      rw [hsum_eq, norm_mul, norm_eReal, one_mul]
      calc ‖∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p,
              g_hat r * ψ_hat s * eMod p ((h : ℤ) * (q1 : ℤ) + (r : ℤ) * (q0 : ℤ)) *
                ∑ j ∈ Finset.range p,
                  eMod p (((h : ℤ) * (c2 : ℤ)) * (j : ℤ) ^ 2 +
                    ((h : ℤ) * (u : ℤ) + (r : ℤ) * (M : ℤ) + (s : ℤ)) * (j : ℤ))‖
          ≤ ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p,
              ‖g_hat r * ψ_hat s * eMod p ((h : ℤ) * (q1 : ℤ) + (r : ℤ) * (q0 : ℤ)) *
                ∑ j ∈ Finset.range p,
                  eMod p (((h : ℤ) * (c2 : ℤ)) * (j : ℤ) ^ 2 +
                    ((h : ℤ) * (u : ℤ) + (r : ℤ) * (M : ℤ) + (s : ℤ)) * (j : ℤ))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ = ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p,
              ‖g_hat r‖ * ‖ψ_hat s‖ * Real.sqrt (p : ℝ) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [norm_mul, norm_mul, norm_mul,
                show ‖eMod p ((h : ℤ) * (q1 : ℤ) + (r : ℤ) * (q0 : ℤ))‖ = 1 from norm_eReal _,
                mul_one, norm_quad_gauss_sum hp (by omega) hndvd_hc2]
        _ = (∑ r ∈ Finset.range p, ‖g_hat r‖) * (∑ s ∈ Finset.range p, ‖ψ_hat s‖) *
              Real.sqrt (p : ℝ) := by
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
    -- Bound ∑ ‖g_hat r‖ ≤ 2 * log p and ∑ ‖ψ_hat s‖ ≤ 2 * log p
    have hL1_g : ∑ r ∈ Finset.range p, ‖g_hat r‖ ≤ 2 * Real.log (p : ℝ) := by
      have hrewrite : ∀ r, g_hat r =
          (1 / (p : ℂ)) * ∑ y ∈ Finset.range ((p - 1) / 2),
            eReal (-(((r : ℝ) + (h : ℝ) / (p : ℝ)) * (y : ℝ)) / (p : ℝ)) := by
        intro r; dsimp only [g_hat, g, ind1]
        have hsub : Finset.range ((p - 1) / 2) ⊆ Finset.range p := by
          intro y hy; rw [Finset.mem_range] at hy ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine congrArg (fun z : ℂ => (1 / (p : ℂ)) * z) ?_
          refine Finset.sum_congr rfl fun y hy => ?_
          have hy_lt : y < (p - 1) / 2 := Finset.mem_range.mp hy
          simp only [hy_lt, ↓reduceIte, one_mul, eMod]
          rw [← eReal_add]; refine congrArg eReal ?_
          rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
          field_simp [hp_rne]; ring
        · intro y _ hy
          have hge : ¬(y < (p - 1) / 2) := fun hlt => hy (Finset.mem_range.mpr hlt)
          simp [hge]
      rw [Finset.sum_congr rfl (fun r _ => congrArg norm (hrewrite r))]
      exact l1_norm_twisted_interval_le hp100 hp_odd (by omega) ((h : ℝ) / (p : ℝ))
    have hL1_ψ : ∑ s ∈ Finset.range p, ‖ψ_hat s‖ ≤ 2 * Real.log (p : ℝ) := by
      have hrewrite : ∀ s, ψ_hat s =
          (1 / (p : ℂ)) * ∑ y ∈ Finset.range p,
            eReal (-(((s : ℝ) + -((h : ℝ) * (M : ℝ) / (p : ℝ))) * (y : ℝ)) / (p : ℝ)) := by
        intro s; dsimp only [ψ_hat, ψ]
        refine congrArg (fun z : ℂ => (1 / (p : ℂ)) * z) ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [eMod]; rw [← eReal_add]; refine congrArg eReal ?_
        rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
        field_simp [hp_rne]; ring
      rw [Finset.sum_congr rfl (fun s _ => congrArg norm (hrewrite s))]
      exact l1_norm_twisted_interval_le hp100 hp_odd le_rfl (-((h : ℝ) * (M : ℝ) / (p : ℝ)))
    have hg_nn : 0 ≤ ∑ r ∈ Finset.range p, ‖g_hat r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hψ_nn : 0 ≤ ∑ s ∈ Finset.range p, ‖ψ_hat s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc ‖∑ j ∈ Finset.range p, ind1 (d1 j) * eMod p ((h : ℤ) * (d2 j : ℤ))‖
        ≤ (∑ r ∈ Finset.range p, ‖g_hat r‖) * (∑ s ∈ Finset.range p, ‖ψ_hat s‖) *
            Real.sqrt (p : ℝ) := htri
      _ ≤ (2 * Real.log (p : ℝ)) * (2 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by
          gcongr
      _ = 4 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by ring
  -- Combine main term + error term
  set E : ℂ := ∑ h ∈ Finset.Ico 1 p, ind2_hat h *
    ∑ j ∈ Finset.range p, ind1 (d1 j) * eMod p ((h : ℤ) * (d2 j : ℤ))
  have hE_norm : ‖E‖ ≤ 8 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 := by
    calc ‖E‖
        ≤ ∑ h ∈ Finset.Ico 1 p,
            ‖ind2_hat h * ∑ j ∈ Finset.range p, ind1 (d1 j) * eMod p ((h : ℤ) * (d2 j : ℤ))‖ :=
          norm_sum_le _ _
      _ = ∑ h ∈ Finset.Ico 1 p,
            ‖ind2_hat h‖ * ‖∑ j ∈ Finset.range p, ind1 (d1 j) * eMod p ((h : ℤ) * (d2 j : ℤ))‖ :=
          Finset.sum_congr rfl fun _ _ => norm_mul _ _
      _ ≤ ∑ h ∈ Finset.Ico 1 p,
            ‖ind2_hat h‖ * (4 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hmode h hh) (norm_nonneg _)
      _ = (∑ h ∈ Finset.Ico 1 p, ‖ind2_hat h‖) *
            (4 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by rw [← Finset.sum_mul]
      _ ≤ (2 * Real.log (p : ℝ)) * (4 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hL1_ind2 (by positivity)
      _ = 8 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 := by ring
  have hreal_eq : (((Finset.range p).filter (fun j => badDigits p 2 (A j))).card : ℝ) =
      ((p : ℝ) ^ 2 - 1) / (4 * (p : ℝ)) + E.re := by
    have hc := hcard_c
    rw [hexpand, hmain_eq] at hc
    have hre := congrArg Complex.re hc
    rw [Complex.add_re, Complex.ofReal_re] at hre
    simpa only [Complex.natCast_re] using hre
  rw [hreal_eq]
  linarith [(le_abs_self E.re).trans ((Complex.abs_re_le_norm E).trans hE_norm)]

/-- Unified `m`-digit geometric-series block bound (regime d, `3 ≤ m ≤ 11`):
    over any complete block `k ∈ [0, p^(m-1))` of `quadA a0 M_tilde c2 p k` with `p ∤ M_tilde`
    and `p ∤ c2`, the count of `k` satisfying `badDigits p m` is at most
    `2^{-m} * p^{m-1} + C_m * p^{m-2} * (log p)^{m+2}`. -/
theorem regime_d_block_bound (m : ℕ) (hm3 : 3 ≤ m) (hm11 : m ≤ 11) :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ (p a0 M_tilde c2 : ℕ), p.Prime → 100 < p → ¬(p ∣ M_tilde) → ¬(p ∣ c2) →
        (((Finset.range (p ^ (m - 1))).filter (fun k => badDigits p m
          (quadA a0 M_tilde c2 p k))).card : ℝ) ≤
        (2 : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ (m - 1) +
        C_m * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ (m + 2) := by
  refine ⟨28, by norm_num, ?_⟩
  intro p a0 M_tilde c2 hp hp100 hM hc2
  have hp_pos : 0 < p := hp.pos
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_rne : (p : ℝ) ≠ 0 := hp_rpos.ne'
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; omega
  have hlog_gt4 : 4 < Real.log (p : ℝ) := four_lt_log_of_gt_100 hp100
  have hlog_ge1 : 1 ≤ Real.log (p : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  set A : ℕ → ℕ := fun k => quadA a0 M_tilde c2 p k
  set pm2 : ℕ := p ^ (m - 2)
  set pm1 : ℕ := p ^ (m - 1)
  have hpm2_pos : 0 < pm2 := pow_pos hp_pos (m - 2)
  have hpm1_eq : pm1 = pm2 * p := by
    dsimp only [pm1, pm2]
    rw [← pow_succ]; congr 1; omega
  -- Linearized approximation B j ℓ ≡ A (j + pm2 * ℓ) (mod p^m)
  let B : ℕ → ℕ → ℕ := fun j ℓ => A j + pm2 * (M_tilde + 2 * c2 * p * j) * ℓ
  have hB_bad : ∀ j ℓ, badDigits p m (A (j + pm2 * ℓ)) ↔ badDigits p m (B j ℓ) := by
    intro j ℓ
    rw [← badDigits_mod_eq (x := A (j + pm2 * ℓ)) (by omega : 1 ≤ m),
        ← badDigits_mod_eq (x := B j ℓ) (by omega : 1 ≤ m)]
    have hpow_ge : m ≤ 2 * (m - 2) + 1 := by omega
    have hdiff : A (j + pm2 * ℓ) = B j ℓ + p ^ (2 * (m - 2) + 1) * (c2 * ℓ ^ 2) := by
      dsimp only [A, B, quadA, pm2]
      have hsq : p * (p ^ (m - 2)) ^ 2 = p ^ (2 * (m - 2) + 1) := by
        rw [← pow_mul, mul_comm p, ← pow_succ]; congr 1; ring
      calc a0 + M_tilde * (j + p ^ (m - 2) * ℓ) + c2 * p * (j + p ^ (m - 2) * ℓ) ^ 2
          = a0 + M_tilde * j + c2 * p * j ^ 2 +
              p ^ (m - 2) * (M_tilde + 2 * c2 * p * j) * ℓ +
              (p * (p ^ (m - 2)) ^ 2) * (c2 * ℓ ^ 2) := by ring
        _ = _ := by rw [hsq]
    have hdvd : p ^ m ∣ p ^ (2 * (m - 2) + 1) * (c2 * ℓ ^ 2) :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hpow_ge) _
    rw [hdiff, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
  -- Digits d_{m-1} and d_m of B j ℓ
  let dm1_0 : ℕ → ℕ := fun j => (A j / pm2) % p
  let dm_0 : ℕ → ℕ := fun j => (A j / pm1) % p
  let dm1 : ℕ → ℕ → ℕ := fun j ℓ => (dm1_0 j + M_tilde * ℓ) % p
  let dm : ℕ → ℕ → ℕ := fun j ℓ => (B j ℓ / pm1) % p
  have hB_div_pm2 : ∀ j ℓ, B j ℓ / pm2 = A j / pm2 + (M_tilde + 2 * c2 * p * j) * ℓ := by
    intro j ℓ; dsimp only [B]
    rw [show pm2 * (M_tilde + 2 * c2 * p * j) * ℓ = pm2 * ((M_tilde + 2 * c2 * p * j) * ℓ) by ring]
    exact Nat.add_mul_div_left _ _ hpm2_pos
  have hB_div_pm1 : ∀ j ℓ, B j ℓ / pm1 =
      A j / pm1 + 2 * c2 * j * ℓ + (dm1_0 j + M_tilde * ℓ) / p := by
    intro j ℓ
    rw [show B j ℓ / pm1 = (B j ℓ / pm2) / p by rw [hpm1_eq, Nat.div_div_eq_div_mul]]
    rw [hB_div_pm2]
    have hsplit_Aj : A j / pm2 = p * (A j / pm1) + dm1_0 j := by
      have hdm := Nat.div_add_mod (A j / pm2) p
      have hdiv : A j / pm2 / p = A j / pm1 := by rw [hpm1_eq, Nat.div_div_eq_div_mul]
      dsimp only [dm1_0]; rw [← hdiv]; exact hdm.symm
    rw [hsplit_Aj]
    rw [show p * (A j / pm1) + dm1_0 j + (M_tilde + 2 * c2 * p * j) * ℓ =
        (dm1_0 j + M_tilde * ℓ) + p * (A j / pm1 + 2 * c2 * j * ℓ) by ring]
    rw [Nat.add_mul_div_left _ _ hp_pos]
    ring
  have hB_dm1 : ∀ j ℓ, (B j ℓ / pm2) % p = dm1 j ℓ := by
    intro j ℓ
    rw [hB_div_pm2]
    dsimp only [dm1, dm1_0]
    rw [show A j / pm2 + (M_tilde + 2 * c2 * p * j) * ℓ =
        (A j / pm2 + M_tilde * ℓ) + p * (2 * c2 * j * ℓ) by ring]
    rw [Nat.add_mul_mod_self_left, Nat.add_mod (A j / pm2) (M_tilde * ℓ),
        Nat.add_mod ((A j / pm2) % p) (M_tilde * ℓ), Nat.mod_mod]
  have hbad_split : ∀ j ℓ,
      badDigits p m (B j ℓ) ↔
      badDigits p (m - 2) (A j) ∧ dm1 j ℓ < (p + 1) / 2 ∧ dm j ℓ < (p + 1) / 2 := by
    intro j ℓ
    unfold badDigits
    constructor
    · rintro ⟨h0, hs⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · have hdvd : p ∣ pm2 := dvd_pow_self p (by omega)
        have hm0 : B j ℓ % p = A j % p := by
          dsimp only [B]
          rw [show pm2 * (M_tilde + 2 * c2 * p * j) * ℓ =
              p * ((pm2 / p) * (M_tilde + 2 * c2 * p * j) * ℓ) by
                have := Nat.mul_div_cancel' hdvd
                calc pm2 * (M_tilde + 2 * c2 * p * j) * ℓ
                    = (p * (pm2 / p)) * (M_tilde + 2 * c2 * p * j) * ℓ := by rw [this]
                  _ = _ := by ring]
          exact Nat.add_mul_mod_self_left _ _ _
        rwa [hm0] at h0
      · intro r hr
        rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm2⟩
        have hpow : pm2 = p ^ r * p ^ (m - 2 - r) := by
          dsimp only [pm2]; rw [← pow_add]; congr 1; omega
        have hdiv : B j ℓ / p ^ r = A j / p ^ r +
            p ^ (m - 2 - r) * ((M_tilde + 2 * c2 * p * j) * ℓ) := by
          dsimp only [B]
          rw [hpow, show p ^ r * p ^ (m - 2 - r) * (M_tilde + 2 * c2 * p * j) * ℓ =
              p ^ r * (p ^ (m - 2 - r) * ((M_tilde + 2 * c2 * p * j) * ℓ)) by ring]
          exact Nat.add_mul_div_left _ _ (pow_pos hp_pos r)
        have hdvd : p ∣ p ^ (m - 2 - r) := dvd_pow_self p (by omega)
        have hmod_eq : (B j ℓ / p ^ r) % p = (A j / p ^ r) % p := by
          rw [hdiv, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_mul,
              Nat.zero_mod, add_zero, Nat.mod_mod]
        rw [← hmod_eq]
        exact hs r (Finset.mem_Ico.mpr ⟨hr1, by omega⟩)
      · rw [← hB_dm1]; exact hs (m - 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      · exact hs (m - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · rintro ⟨⟨h0, hs⟩, hm1_lt, hm_lt⟩
      refine ⟨?_, ?_⟩
      · have hdvd : p ∣ pm2 := dvd_pow_self p (by omega)
        have hm0 : B j ℓ % p = A j % p := by
          dsimp only [B]
          rw [show pm2 * (M_tilde + 2 * c2 * p * j) * ℓ =
              p * ((pm2 / p) * (M_tilde + 2 * c2 * p * j) * ℓ) by
                have := Nat.mul_div_cancel' hdvd
                calc pm2 * (M_tilde + 2 * c2 * p * j) * ℓ
                    = (p * (pm2 / p)) * (M_tilde + 2 * c2 * p * j) * ℓ := by rw [this]
                  _ = _ := by ring]
          exact Nat.add_mul_mod_self_left _ _ _
        rwa [hm0]
      · intro r hr
        rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩
        by_cases hlt : r < m - 2
        · have hpow : pm2 = p ^ r * p ^ (m - 2 - r) := by
            dsimp only [pm2]; rw [← pow_add]; congr 1; omega
          have hdiv : B j ℓ / p ^ r = A j / p ^ r +
              p ^ (m - 2 - r) * ((M_tilde + 2 * c2 * p * j) * ℓ) := by
            dsimp only [B]
            rw [hpow, show p ^ r * p ^ (m - 2 - r) * (M_tilde + 2 * c2 * p * j) * ℓ =
                p ^ r * (p ^ (m - 2 - r) * ((M_tilde + 2 * c2 * p * j) * ℓ)) by ring]
            exact Nat.add_mul_div_left _ _ (pow_pos hp_pos r)
          have hdvd : p ∣ p ^ (m - 2 - r) := dvd_pow_self p (by omega)
          have hmod_eq : (B j ℓ / p ^ r) % p = (A j / p ^ r) % p := by
            rw [hdiv, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_mul,
                Nat.zero_mod, add_zero, Nat.mod_mod]
          rw [hmod_eq]; exact hs r (Finset.mem_Ico.mpr ⟨hr1, hlt⟩)
        · by_cases heq1 : r = m - 2
          · subst heq1; rwa [hB_dm1]
          · have heq2 : r = m - 1 := by omega
            subst heq2; exact hm_lt
  let ind_low : ℕ → ℂ := fun j => if badDigits p (m - 2) (A j) then 1 else 0
  let ind2 : ℕ → ℂ := fun d => if d < (p + 1) / 2 then 1 else 0
  let ind2_hat : ℕ → ℂ := fun h =>
    (1 / (p : ℂ)) * ∑ y ∈ Finset.range p, ind2 y * eMod p (-(h : ℤ) * (y : ℤ))
  -- Rewrite cardinality as double sum and expand ind2 (dm j ℓ)
  have hcard_c : (((Finset.range pm1).filter (fun k => badDigits p m (A k))).card : ℂ) =
      ind2_hat 0 * (∑ j ∈ Finset.range pm2, ind_low j * ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ)) +
      ∑ h ∈ Finset.Ico 1 p, ind2_hat h *
        ∑ j ∈ Finset.range pm2, ind_low j *
          ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ)) := by
    have hstep1 : (((Finset.range pm1).filter (fun k => badDigits p m (A k))).card : ℂ) =
        ∑ j ∈ Finset.range pm2, ∑ ℓ ∈ Finset.range p,
          ind_low j * (ind2 (dm1 j ℓ) * ind2 (dm j ℓ)) := by
      calc (((Finset.range pm1).filter (fun k => badDigits p m (A k))).card : ℂ)
          = ∑ k ∈ Finset.range pm1, (if badDigits p m (A k) then (1 : ℂ) else 0) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ j ∈ Finset.range pm2, ∑ ℓ ∈ Finset.range p,
              (if badDigits p m (A (j + pm2 * ℓ)) then (1 : ℂ) else 0) := by
            rw [hpm1_eq]; exact sum_range_mul_decomp hpm2_pos _
        _ = ∑ j ∈ Finset.range pm2, ∑ ℓ ∈ Finset.range p,
              ind_low j * (ind2 (dm1 j ℓ) * ind2 (dm j ℓ)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
            simp only [hB_bad, hbad_split]
            dsimp only [ind_low, ind2]
            by_cases h0 : badDigits p (m - 2) (A j) <;>
              by_cases h1 : dm1 j ℓ < (p + 1) / 2 <;>
              by_cases h2 : dm j ℓ < (p + 1) / 2 <;> simp [h0, h1, h2]
    rw [hstep1]
    have hexp_inner : ∀ j ℓ, ind_low j * (ind2 (dm1 j ℓ) * ind2 (dm j ℓ)) =
        ∑ h ∈ Finset.range p, ind2_hat h *
          (ind_low j * (ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ)))) := by
      intro j ℓ
      rw [show ind2 (dm j ℓ) = ∑ h ∈ Finset.range p, ind2_hat h * eMod p ((h : ℤ) * (dm j ℓ : ℤ)) from
            fourier_inversion_range hp_pos ind2 (Nat.mod_lt _ hp_pos),
          Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => by ring
    simp_rw [hexp_inner]
    have hswap : ∑ j ∈ Finset.range pm2, ∑ ℓ ∈ Finset.range p,
          ∑ h ∈ Finset.range p, ind2_hat h *
            (ind_low j * (ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ)))) =
        ∑ h ∈ Finset.range p, ind2_hat h *
          ∑ j ∈ Finset.range pm2, ind_low j *
            ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ)) := by
      trans ∑ j ∈ Finset.range pm2, ∑ h ∈ Finset.range p,
          ind2_hat h * (ind_low j *
            ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ)))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum ..).symm
    rw [hswap]
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp [eMod, eReal]
  -- Evaluate h = 0 main term using card_badDigits_quadA
  have hmain_eq :
      ind2_hat 0 * (∑ j ∈ Finset.range pm2, ind_low j * ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ)) =
      (((((p - 1) / 2 : ℕ) : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ (m - 1) / (p : ℝ)) : ℝ) := by
    have hℓ_sum : ∀ j, ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) = (((p + 1) / 2 : ℕ) : ℂ) := by
      intro j
      dsimp only [dm1]
      rw [sum_affine_mod_eq hp hM ind2]
      dsimp only [ind2]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (Finset.range p).filter (fun d => d < (p + 1) / 2) = Finset.range ((p + 1) / 2) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    have hj_sum : ∑ j ∈ Finset.range pm2, ind_low j =
        ((((p - 1) / 2) * ((p + 1) / 2) ^ (m - 3) : ℕ) : ℂ) := by
      dsimp only [ind_low]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcnt := card_badDigits_quadA (a0 := a0) (c2 := c2) hp (by omega) hM (by omega : 1 ≤ m - 2)
      have hsub : m - 2 - 1 = m - 3 := by omega
      rw [hsub] at hcnt
      exact_mod_cast hcnt
    have hhat0 : ind2_hat 0 = (((p + 1) / 2 : ℕ) : ℂ) / (p : ℂ) := by
      dsimp only [ind2_hat]
      have : ∀ y, ind2 y * eMod p (-((0 : ℕ) : ℤ) * (y : ℤ)) = ind2 y := by
        intro y; simp [eMod, eReal]
      rw [Finset.sum_congr rfl (fun y _ => this y)]
      dsimp only [ind2]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (Finset.range p).filter (fun d => d < (p + 1) / 2) = Finset.range ((p + 1) / 2) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]; ring
    rw [Finset.sum_congr rfl (fun j _ => by rw [hℓ_sum]), ← Finset.sum_mul, hj_sum, hhat0]
    have hpow_m : (((p + 1) / 2 : ℕ) : ℂ) ^ (m - 3) * (((p + 1) / 2 : ℕ) : ℂ) *
        (((p + 1) / 2 : ℕ) : ℂ) = (((p + 1) / 2 : ℕ) : ℂ) ^ (m - 1) := by
      have : m - 3 + 1 + 1 = m - 1 := by omega
      rw [← pow_succ, ← pow_succ, this]
    push_cast
    rw [← hpow_m]; ring
  -- Bound main term ≤ 2^{-m} * p^{m-1} + 20 * p^{m-2}
  have hmain_le :
      (((p - 1) / 2 : ℕ) : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ (m - 1) / (p : ℝ) ≤
      (2 : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ (m - 1) + 20 * (p : ℝ) ^ (m - 2) := by
    have hm1_r : (((p - 1) / 2 : ℕ) : ℝ) ≤ (p : ℝ) / 2 := by
      have hnat : 2 * ((p - 1) / 2) ≤ p := by omega
      have hcast : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul]; exact Nat.cast_le.mpr hnat
      linarith
    have hm2_r : (((p + 1) / 2 : ℕ) : ℝ) = ((p : ℝ) / 2) * (1 + 1 / (p : ℝ)) := by
      have hnat : 2 * ((p + 1) / 2) = p + 1 := by omega
      have hcast : (2 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) + 1 := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, hnat, Nat.cast_add, Nat.cast_one]
      field_simp [hp_rne]; linarith
    have h1x_le : (1 + 1 / (p : ℝ)) ^ (m - 1) ≤ 1 + 20 / (p : ℝ) := by
      have hx0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      have hx1 : 1 / (p : ℝ) ≤ 1 / 100 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (show 100 ≤ p by omega))
      have hlin := one_add_pow_le_linear (k := m - 1) (by omega) hx0 hx1
      have hmk : 2 * ((m - 1 : ℕ) : ℝ) ≤ 20 := by
        exact_mod_cast (show 2 * (m - 1) ≤ 20 by omega)
      have hmul : 2 * ((m - 1 : ℕ) : ℝ) * (1 / (p : ℝ)) ≤ 20 * (1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hmk hx0
      rw [show 20 * (1 / (p : ℝ)) = 20 / (p : ℝ) by ring] at hmul
      linarith
    have h2m : (2 : ℝ) ^ (-(m : ℤ)) = ((1 : ℝ) / 2) ^ m := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hpow_p : (p : ℝ) ^ (m - 1) = (p : ℝ) ^ (m - 2) * (p : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    calc (((p - 1) / 2 : ℕ) : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ (m - 1) / (p : ℝ)
        ≤ ((p : ℝ) / 2) * (((p : ℝ) / 2) * (1 + 1 / (p : ℝ))) ^ (m - 1) / (p : ℝ) := by
          rw [hm2_r]; gcongr
      _ = ((1 : ℝ) / 2) ^ m * (p : ℝ) ^ (m - 1) * (1 + 1 / (p : ℝ)) ^ (m - 1) := by
          have h2pow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m - 1) = (1 / 2 : ℝ) ^ m := by
            rw [mul_comm, ← pow_succ]; congr 1; omega
          rw [mul_pow, show ((p : ℝ) / 2) = (p : ℝ) * (1 / 2 : ℝ) by ring, mul_pow]
          calc (p : ℝ) * (1 / 2 : ℝ) *
                  ((p : ℝ) ^ (m - 1) * (1 / 2 : ℝ) ^ (m - 1) * (1 + 1 / (p : ℝ)) ^ (m - 1)) / (p : ℝ)
              = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) * (p : ℝ) ^ (m - 1) *
                  (1 + 1 / (p : ℝ)) ^ (m - 1) := by field_simp [hp_rne]
            _ = (1 / 2 : ℝ) ^ m * (p : ℝ) ^ (m - 1) * (1 + 1 / (p : ℝ)) ^ (m - 1) := by rw [h2pow]
      _ ≤ ((1 : ℝ) / 2) ^ m * (p : ℝ) ^ (m - 1) * (1 + 20 / (p : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ (m - 1) +
            ((1 : ℝ) / 2) ^ m * (20 * (p : ℝ) ^ (m - 2)) := by
          rw [h2m, hpow_p]; field_simp [hp_rne]
      _ ≤ (2 : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ (m - 1) + 20 * (p : ℝ) ^ (m - 2) := by
          have hhalf_le : ((1 : ℝ) / 2) ^ m ≤ 1 := by
            exact pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [show (0 : ℝ) ≤ 20 * (p : ℝ) ^ (m - 2) by positivity]
  -- Bound ∑_{h ∈ Ico 1 p} ‖ind2_hat h‖ ≤ 2 * log p
  have hL1_ind2 : ∑ h ∈ Finset.Ico 1 p, ‖ind2_hat h‖ ≤ 2 * Real.log (p : ℝ) := by
    have hle : ∑ h ∈ Finset.Ico 1 p, ‖ind2_hat h‖ ≤ ∑ h ∈ Finset.range p, ‖ind2_hat h‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => by
        rw [Finset.mem_range]; exact (Finset.mem_Ico.mp hh).2) (fun _ _ _ => norm_nonneg _)
    have hrewrite : ∀ h, ind2_hat h =
        (1 / (p : ℂ)) * ∑ y ∈ Finset.range ((p + 1) / 2),
          eReal (-(((h : ℝ) + 0) * (y : ℝ)) / (p : ℝ)) := by
      intro h; dsimp only [ind2_hat, ind2]
      have hsub : Finset.range ((p + 1) / 2) ⊆ Finset.range p := by
        intro y hy; rw [Finset.mem_range] at hy ⊢; omega
      rw [← Finset.sum_subset hsub]
      · refine congrArg (fun z : ℂ => (1 / (p : ℂ)) * z) ?_
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_lt : y < (p + 1) / 2 := Finset.mem_range.mp hy
        simp only [hy_lt, ↓reduceIte, one_mul, eMod]
        refine congrArg eReal ?_
        rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]; ring
      · intro y _ hy
        have hge : ¬(y < (p + 1) / 2) := fun hlt => hy (Finset.mem_range.mpr hlt)
        simp [hge]
    refine hle.trans ?_
    rw [Finset.sum_congr rfl (fun h _ => congrArg norm (hrewrite h))]
    exact l1_norm_twisted_interval_le hp100 hp_odd (by omega) 0
  -- Bound each mode h ∈ Ico 1 p by 4 * p^{m-2} * (log p)^2
  have hmode : ∀ h ∈ Finset.Ico 1 p,
      ‖∑ j ∈ Finset.range pm2, ind_low j *
        ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ))‖ ≤
      4 * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ 2 := by
    intro h hh
    rcases Finset.mem_Ico.mp hh with ⟨hh1, hhp⟩
    have hnotdvd_2hc2 : ¬(p ∣ 2 * h * c2) := by
      intro hd
      rcases hp.dvd_mul.mp hd with h2h | hc2_d
      · rcases hp.dvd_mul.mp h2h with h2 | hh_d
        · have := Nat.le_of_dvd (by norm_num) h2; omega
        · have := Nat.le_of_dvd (by omega) hh_d; omega
      · exact hc2 hc2_d
    let g : ℕ → ℂ := fun d => ind2 d * eReal (-((h : ℝ) * (d : ℝ)) / ((p : ℝ) ^ 2))
    let g_hat : ℕ → ℂ := fun r =>
      (1 / (p : ℂ)) * ∑ y ∈ Finset.range p, g y * eMod p (-(r : ℤ) * (y : ℤ))
    -- Factor and expand inner ℓ-sum for each j
    have hinner_eq : ∀ j,
        ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ)) =
        eReal ((h : ℝ) * (dm_0 j : ℝ) / (p : ℝ) + (h : ℝ) * (dm1_0 j : ℝ) / ((p : ℝ) ^ 2)) *
          ∑ r ∈ Finset.range p, g_hat r * eMod p ((r : ℤ) * (dm1_0 j : ℤ)) *
            ∑ ℓ ∈ Finset.range p,
              eReal ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * (j : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ)) := by
      intro j
      have hterm : ∀ ℓ ∈ Finset.range p,
          ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ)) =
          eReal ((h : ℝ) * (dm_0 j : ℝ) / (p : ℝ) + (h : ℝ) * (dm1_0 j : ℝ) / ((p : ℝ) ^ 2)) *
            ∑ r ∈ Finset.range p, g_hat r * eMod p ((r : ℤ) * (dm1_0 j : ℤ)) *
              eReal ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * (j : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ)) := by
        intro ℓ _
        -- Replace dm j ℓ by B j ℓ / pm1 modulo p
        have hdvd_dm : (p : ℤ) ∣ ((h : ℤ) * ((B j ℓ / pm1 : ℕ) : ℤ) - (h : ℤ) * (dm j ℓ : ℤ)) := by
          have hdm := Nat.div_add_mod (B j ℓ / pm1) p
          have hz : ((B j ℓ / pm1 : ℕ) : ℤ) - (dm j ℓ : ℤ) =
              (p : ℤ) * ((B j ℓ / pm1 / p : ℕ) : ℤ) := by
            dsimp only [dm]; omega
          refine ⟨(h : ℤ) * ((B j ℓ / pm1 / p : ℕ) : ℤ), ?_⟩
          rw [← mul_sub, hz]; ring
        have hdvd_dm0 : (p : ℤ) ∣ ((h : ℤ) * ((A j / pm1 : ℕ) : ℤ) - (h : ℤ) * (dm_0 j : ℤ)) := by
          have hdm := Nat.div_add_mod (A j / pm1) p
          have hz : ((A j / pm1 : ℕ) : ℤ) - (dm_0 j : ℤ) =
              (p : ℤ) * ((A j / pm1 / p : ℕ) : ℤ) := by
            dsimp only [dm_0]; omega
          refine ⟨(h : ℤ) * ((A j / pm1 / p : ℕ) : ℤ), ?_⟩
          rw [← mul_sub, hz]; ring
        have he_dm : eMod p ((h : ℤ) * (dm j ℓ : ℤ)) =
            eMod p ((h : ℤ) * ((dm_0 j : ℤ) + 2 * (c2 : ℤ) * (j : ℤ) * (ℓ : ℤ) +
              ((dm1_0 j + M_tilde * ℓ) / p : ℕ))) := by
          rw [← eMod_eq_of_dvd_sub hp_pos hdvd_dm, hB_div_pm1]
          apply eMod_eq_of_dvd_sub hp_pos
          rcases hdvd_dm0 with ⟨q, hq⟩
          exact ⟨q, by simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith⟩
        rw [he_dm]
        have hdm_carry : (p : ℝ) * (((dm1_0 j + M_tilde * ℓ) / p : ℕ) : ℝ) + (dm1 j ℓ : ℝ) =
            (dm1_0 j : ℝ) + (M_tilde : ℝ) * (ℓ : ℝ) := by
          dsimp only [dm1]; exact_mod_cast Nat.div_add_mod (dm1_0 j + M_tilde * ℓ) p
        have harg : (((h : ℤ) * ((dm_0 j : ℤ) + 2 * (c2 : ℤ) * (j : ℤ) * (ℓ : ℤ) +
              ((dm1_0 j + M_tilde * ℓ) / p : ℕ)) : ℤ) : ℝ) / (p : ℝ) =
            ((h : ℝ) * (dm_0 j : ℝ) / (p : ℝ) + (h : ℝ) * (dm1_0 j : ℝ) / ((p : ℝ) ^ 2)) +
            -((h : ℝ) * (dm1 j ℓ : ℝ)) / ((p : ℝ) ^ 2) +
            (2 * (h : ℝ) * (c2 : ℝ) * (j : ℝ) / (p : ℝ) * (ℓ : ℝ) +
              (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ)) := by
          simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
          field_simp [hp_rne]; nlinarith
        have hfac_ℓ : ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * ((dm_0 j : ℤ) +
              2 * (c2 : ℤ) * (j : ℤ) * (ℓ : ℤ) + ((dm1_0 j + M_tilde * ℓ) / p : ℕ))) =
            eReal ((h : ℝ) * (dm_0 j : ℝ) / (p : ℝ) + (h : ℝ) * (dm1_0 j : ℝ) / ((p : ℝ) ^ 2)) *
              (g (dm1 j ℓ) * eReal (2 * (h : ℝ) * (c2 : ℝ) * (j : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ))) := by
          dsimp only [g, eMod]; rw [harg, eReal_add, eReal_add]; ring
        rw [hfac_ℓ]
        refine congrArg (eReal ((h : ℝ) * (dm_0 j : ℝ) / (p : ℝ) +
          (h : ℝ) * (dm1_0 j : ℝ) / ((p : ℝ) ^ 2)) * ·) ?_
        rw [fourier_inversion_range hp_pos g (Nat.mod_lt _ hp_pos), Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        have he_dm1 : eMod p ((r : ℤ) * (dm1 j ℓ : ℤ)) =
            eMod p ((r : ℤ) * ((dm1_0 j : ℤ) + (M_tilde : ℤ) * (ℓ : ℤ))) := by
          apply eMod_eq_of_dvd_sub hp_pos
          have hdm := Nat.div_add_mod (dm1_0 j + M_tilde * ℓ) p
          have hz : (dm1 j ℓ : ℤ) - ((dm1_0 j : ℤ) + (M_tilde : ℤ) * (ℓ : ℤ)) =
              -(p : ℤ) * (((dm1_0 j + M_tilde * ℓ) / p : ℕ) : ℤ) := by
            have hdm_z : (p : ℤ) * (((dm1_0 j + M_tilde * ℓ) / p : ℕ) : ℤ) +
                (((dm1_0 j + M_tilde * ℓ) % p : ℕ) : ℤ) =
                (dm1_0 j : ℤ) + (M_tilde : ℤ) * (ℓ : ℤ) := by exact_mod_cast hdm
            dsimp only [dm1]; linarith
          refine ⟨-(r : ℤ) * (((dm1_0 j + M_tilde * ℓ) / p : ℕ) : ℤ), ?_⟩
          rw [← mul_sub, hz]; ring
        rw [he_dm1]
        have he_comb :
            eMod p ((r : ℤ) * ((dm1_0 j : ℤ) + (M_tilde : ℤ) * (ℓ : ℤ))) *
              eReal (2 * (h : ℝ) * (c2 : ℝ) * (j : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ)) =
            eMod p ((r : ℤ) * (dm1_0 j : ℤ)) *
              eReal ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * (j : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ)) := by
          dsimp only [eMod]; rw [← eReal_add, ← eReal_add]
          refine congrArg eReal ?_
          push_cast; field_simp [hp_rne]; ring
        calc g_hat r * eMod p ((r : ℤ) * ((dm1_0 j : ℤ) + (M_tilde : ℤ) * (ℓ : ℤ))) *
                eReal (2 * (h : ℝ) * (c2 : ℝ) * (j : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                  (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ))
            = g_hat r * (eMod p ((r : ℤ) * ((dm1_0 j : ℤ) + (M_tilde : ℤ) * (ℓ : ℤ))) *
                eReal (2 * (h : ℝ) * (c2 : ℝ) * (j : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                  (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ))) := by ring
          _ = g_hat r * (eMod p ((r : ℤ) * (dm1_0 j : ℤ)) *
                eReal ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * (j : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                  (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ))) := by rw [he_comb]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      refine congrArg (eReal ((h : ℝ) * (dm_0 j : ℝ) / (p : ℝ) +
        (h : ℝ) * (dm1_0 j : ℝ) / ((p : ℝ) ^ 2)) * ·) ?_
      refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
    -- Bound the sum over j of ‖S_ℓ(j, r)‖ for each r
    have hS_bound : ∀ r : ℕ,
        ∑ j ∈ Finset.range pm2,
          ‖∑ ℓ ∈ Finset.range p,
            eReal ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * (j : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
              (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ))‖ ≤
        2 * (p : ℝ) ^ (m - 2) * Real.log (p : ℝ) := by
      intro r
      let S : ℕ → ℝ := fun j =>
        ‖∑ ℓ ∈ Finset.range p,
          eReal ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * (j : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
            (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ))‖
      have hpm2_split : pm2 = p * p ^ (m - 3) := by
        dsimp only [pm2]
        rw [show m - 2 = (m - 3) + 1 by omega, pow_succ, mul_comm]
      rw [show ∑ j ∈ Finset.range pm2, S j =
          ∑ j0 ∈ Finset.range p, ∑ j1 ∈ Finset.range (p ^ (m - 3)), S (j0 + p * j1) by
        rw [hpm2_split]; exact sum_range_mul_decomp hp_pos S]
      have hper : ∀ j0 j1, S (j0 + p * j1) = S j0 := by
        intro j0 j1; dsimp only [S]; refine congrArg norm ?_
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have harg : ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * ((j0 + p * j1 : ℕ) : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
              (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ)) =
            ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * (j0 : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
              (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ)) +
            ((2 * (h : ℤ) * (c2 : ℤ) * (j1 : ℤ) * (ℓ : ℤ) : ℤ) : ℝ) := by
          push_cast; field_simp [hp_rne]; ring
        rw [harg, eReal_add_int]
      simp_rw [hper, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      have haff : ∑ j0 ∈ Finset.range p, S j0 =
          ∑ s ∈ Finset.range p,
            ‖∑ ℓ ∈ Finset.range p,
              eReal (((s : ℝ) + (h : ℝ) * (M_tilde : ℝ) / (p : ℝ)) * (ℓ : ℝ) / (p : ℝ))‖ := by
        let G : ℕ → ℝ := fun s =>
          ‖∑ ℓ ∈ Finset.range p,
            eReal (((s : ℝ) + (h : ℝ) * (M_tilde : ℝ) / (p : ℝ)) * (ℓ : ℝ) / (p : ℝ))‖
        have hSG : ∀ j0, S j0 = G ((r * M_tilde + 2 * h * c2 * j0) % p) := by
          intro j0; dsimp only [S, G]; refine congrArg norm ?_
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          set q : ℕ := (r * M_tilde + 2 * h * c2 * j0) / p
          have hdm : p * q + (r * M_tilde + 2 * h * c2 * j0) % p = r * M_tilde + 2 * h * c2 * j0 :=
            Nat.div_add_mod _ p
          have hdm_r : (p : ℝ) * (q : ℝ) + (((r * M_tilde + 2 * h * c2 * j0) % p : ℕ) : ℝ) =
              (r : ℝ) * (M_tilde : ℝ) + 2 * (h : ℝ) * (c2 : ℝ) * (j0 : ℝ) := by
            exact_mod_cast hdm
          have harg : ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * (j0 : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ)) =
              ((((r * M_tilde + 2 * h * c2 * j0) % p : ℕ) : ℝ) + (h : ℝ) * (M_tilde : ℝ) / (p : ℝ)) * (ℓ : ℝ) / (p : ℝ) +
              (((q * ℓ : ℕ) : ℤ) : ℝ) := by
            push_cast; field_simp [hp_rne]; rw [← hdm_r]; ring
          rw [harg, eReal_add_int]
        rw [Finset.sum_congr rfl (fun j0 _ => hSG j0)]
        exact sum_affine_mod_eq hp hnotdvd_2hc2 G
      rw [haff]
      have hconj : ∀ s : ℕ,
          ‖∑ ℓ ∈ Finset.range p,
            eReal (((s : ℝ) + (h : ℝ) * (M_tilde : ℝ) / (p : ℝ)) * (ℓ : ℝ) / (p : ℝ))‖ =
          (p : ℝ) * ‖(1 / (p : ℂ)) * ∑ ℓ ∈ Finset.range p,
            eReal (-(((s : ℝ) + (h : ℝ) * (M_tilde : ℝ) / (p : ℝ)) * (ℓ : ℝ)) / (p : ℝ))‖ := by
        intro s
        rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, ← mul_assoc,
            mul_inv_cancel₀ hp_rne, one_mul]
        have hst : star (∑ ℓ ∈ Finset.range p,
            eReal (((s : ℝ) + (h : ℝ) * (M_tilde : ℝ) / (p : ℝ)) * (ℓ : ℝ) / (p : ℝ))) =
          ∑ ℓ ∈ Finset.range p,
            eReal (-(((s : ℝ) + (h : ℝ) * (M_tilde : ℝ) / (p : ℝ)) * (ℓ : ℝ)) / (p : ℝ)) := by
          simp only [star_sum, star_eReal, neg_div]
        rw [← hst, norm_star]
      rw [Finset.sum_congr rfl (fun s _ => hconj s), ← Finset.mul_sum]
      have hl1 := l1_norm_twisted_interval_le hp100 hp_odd le_rfl ((h : ℝ) * (M_tilde : ℝ) / (p : ℝ))
      have hpow_eq : ((p ^ (m - 3) : ℕ) : ℝ) * (p : ℝ) = (p : ℝ) ^ (m - 2) := by
        push_cast; rw [← pow_succ]; congr 1; omega
      calc ((p ^ (m - 3) : ℕ) : ℝ) * ((p : ℝ) *
              ∑ s ∈ Finset.range p, ‖(1 / (p : ℂ)) * ∑ ℓ ∈ Finset.range p,
                eReal (-(((s : ℝ) + (h : ℝ) * (M_tilde : ℝ) / (p : ℝ)) * (ℓ : ℝ)) / (p : ℝ))‖)
          = (p : ℝ) ^ (m - 2) *
              ∑ s ∈ Finset.range p, ‖(1 / (p : ℂ)) * ∑ ℓ ∈ Finset.range p,
                eReal (-(((s : ℝ) + (h : ℝ) * (M_tilde : ℝ) / (p : ℝ)) * (ℓ : ℝ)) / (p : ℝ))‖ := by
            rw [← mul_assoc, hpow_eq]
        _ ≤ (p : ℝ) ^ (m - 2) * (2 * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hl1 (by positivity)
        _ = 2 * (p : ℝ) ^ (m - 2) * Real.log (p : ℝ) := by ring
    -- Bound ∑ ‖g_hat r‖ ≤ 2 * log p
    have hL1_g : ∑ r ∈ Finset.range p, ‖g_hat r‖ ≤ 2 * Real.log (p : ℝ) := by
      have hrewrite : ∀ r, g_hat r =
          (1 / (p : ℂ)) * ∑ y ∈ Finset.range ((p + 1) / 2),
            eReal (-(((r : ℝ) + (h : ℝ) / (p : ℝ)) * (y : ℝ)) / (p : ℝ)) := by
        intro r; dsimp only [g_hat, g, ind2]
        have hsub : Finset.range ((p + 1) / 2) ⊆ Finset.range p := by
          intro y hy; rw [Finset.mem_range] at hy ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine congrArg (fun z : ℂ => (1 / (p : ℂ)) * z) ?_
          refine Finset.sum_congr rfl fun y hy => ?_
          have hy_lt : y < (p + 1) / 2 := Finset.mem_range.mp hy
          simp only [hy_lt, ↓reduceIte, one_mul, eMod]
          rw [← eReal_add]; refine congrArg eReal ?_
          rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
          field_simp [hp_rne]; ring
        · intro y _ hy
          have hge : ¬(y < (p + 1) / 2) := fun hlt => hy (Finset.mem_range.mpr hlt)
          simp [hge]
      rw [Finset.sum_congr rfl (fun r _ => congrArg norm (hrewrite r))]
      exact l1_norm_twisted_interval_le hp100 hp_odd (by omega) ((h : ℝ) / (p : ℝ))
    have hnorm_low : ∀ j, ‖ind_low j‖ ≤ 1 := by
      intro j; dsimp only [ind_low]; split_ifs <;> simp
    calc ‖∑ j ∈ Finset.range pm2, ind_low j *
            ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ))‖
        ≤ ∑ j ∈ Finset.range pm2, ‖ind_low j‖ *
            ‖∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul _ _).le)
      _ ≤ ∑ j ∈ Finset.range pm2,
            ‖∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ))‖ :=
          Finset.sum_le_sum fun j _ => by
            nlinarith [hnorm_low j, norm_nonneg (∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ)))]
      _ ≤ ∑ j ∈ Finset.range pm2, ∑ r ∈ Finset.range p, ‖g_hat r‖ *
            ‖∑ ℓ ∈ Finset.range p,
              eReal ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * (j : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ))‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hinner_eq j, norm_mul, norm_eReal, one_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          rw [norm_mul, norm_mul,
              show ‖eMod p ((r : ℤ) * (dm1_0 j : ℤ))‖ = 1 from norm_eReal _, mul_one]
      _ = ∑ r ∈ Finset.range p, ‖g_hat r‖ *
            ∑ j ∈ Finset.range pm2,
              ‖∑ ℓ ∈ Finset.range p,
                eReal ((((r : ℤ) * (M_tilde : ℤ) + 2 * (h : ℤ) * (c2 : ℤ) * (j : ℤ)) : ℝ) / (p : ℝ) * (ℓ : ℝ) +
                  (h : ℝ) * (M_tilde : ℝ) / ((p : ℝ) ^ 2) * (ℓ : ℝ))‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
      _ ≤ ∑ r ∈ Finset.range p, ‖g_hat r‖ * (2 * (p : ℝ) ^ (m - 2) * Real.log (p : ℝ)) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hS_bound r) (norm_nonneg _)
      _ = (∑ r ∈ Finset.range p, ‖g_hat r‖) * (2 * (p : ℝ) ^ (m - 2) * Real.log (p : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 * Real.log (p : ℝ)) * (2 * (p : ℝ) ^ (m - 2) * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hL1_g (by positivity)
      _ = 4 * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ 2 := by ring
  -- Combine main term + error term
  set E : ℂ := ∑ h ∈ Finset.Ico 1 p, ind2_hat h *
    ∑ j ∈ Finset.range pm2, ind_low j *
      ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ))
  have hE_norm : ‖E‖ ≤ 8 * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ 3 := by
    calc ‖E‖
        ≤ ∑ h ∈ Finset.Ico 1 p, ‖ind2_hat h‖ *
            ‖∑ j ∈ Finset.range pm2, ind_low j *
              ∑ ℓ ∈ Finset.range p, ind2 (dm1 j ℓ) * eMod p ((h : ℤ) * (dm j ℓ : ℤ))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul _ _).le)
      _ ≤ ∑ h ∈ Finset.Ico 1 p, ‖ind2_hat h‖ *
            (4 * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hmode h hh) (norm_nonneg _)
      _ = (∑ h ∈ Finset.Ico 1 p, ‖ind2_hat h‖) *
            (4 * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ 2) := by rw [← Finset.sum_mul]
      _ ≤ (2 * Real.log (p : ℝ)) * (4 * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hL1_ind2 (by positivity)
      _ = 8 * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ 3 := by ring
  have hreal_eq : (((Finset.range pm1).filter (fun k => badDigits p m (A k))).card : ℝ) =
      (((p - 1) / 2 : ℕ) : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ (m - 1) / (p : ℝ) + E.re := by
    have hc := hcard_c
    rw [hmain_eq] at hc
    have hre := congrArg Complex.re hc
    rw [Complex.add_re, Complex.ofReal_re] at hre
    simpa only [Complex.natCast_re] using hre
  have hlog_pow3 : (Real.log (p : ℝ)) ^ 3 ≤ (Real.log (p : ℝ)) ^ (m + 2) :=
    pow_le_pow_right₀ hlog_ge1 (by omega)
  have hlog_pow0 : (1 : ℝ) ≤ (Real.log (p : ℝ)) ^ (m + 2) :=
    one_le_pow₀ hlog_ge1
  rw [hreal_eq]
  have hE_re : E.re ≤ 8 * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ 3 :=
    (le_abs_self E.re).trans ((Complex.abs_re_le_norm E).trans hE_norm)
  have hpm2_nn : (0 : ℝ) ≤ (p : ℝ) ^ (m - 2) := by positivity
  nlinarith

end

end Erdos727
