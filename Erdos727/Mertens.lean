import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Mertens' First and Second Theorems (Elementary, Explicit Constants)

This module proves, completely `sorry`-free:
1. `sum_inv_prime_sq_gt_100_le`: `∑_{100 < p ≤ N, p prime} 1/p^2 ≤ 1/100` (telescoping).
2. `mertens_first`: `|∑_{p ≤ n, p prime} (log p / p) - log n| ≤ 9` for all `n ≥ 1`.
3. `mertens_interval_bound`: `∑_{A < p ≤ B, p prime} 1/p ≤ log(log B / log A) + 27 / log A`
   for all `2 ≤ A < B` (via exact Abel summation + `1 - u/v ≤ log(v/u)`).
4. `mertens_interval_le` and `mertens_regime_c_le` as immediate corollaries.

Only `mertens_ap_mod11_le` remains isolated here for Phase B.
-/

namespace Erdos727

noncomputable section

/-- Tail sum bound for prime reciprocals squared: `∑_{p > 100, p ≤ N} 1/p^2 ≤ 1/100`
    by telescoping `1/n^2 ≤ 1/(n-1) - 1/n`. -/
theorem sum_inv_prime_sq_gt_100_le (N : ℕ) :
    ∑ p ∈ (Finset.Ioc 100 N).filter Nat.Prime, (1 / ((p : ℝ) ^ 2)) ≤ (1 / 100 : ℝ) := by
  have hsub : ∑ p ∈ (Finset.Ioc 100 N).filter Nat.Prime, (1 / ((p : ℝ) ^ 2)) ≤
      ∑ n ∈ Finset.Ioc 100 N, (1 / ((n : ℝ) ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have htel : ∀ k : ℕ, 100 ≤ k →
      ∑ n ∈ Finset.Ioc 100 k, (1 / ((n : ℝ) ^ 2)) ≤ (1 / 100 : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Finset.Ioc 100 (m + 1) = insert (m + 1) (Finset.Ioc 100 m) by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hterm : 1 / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        have heq : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          field_simp; ring
        rw [heq]
        gcongr
        nlinarith
      linarith
  by_cases hN : 100 ≤ N
  · have := htel N hN
    have hnn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have hemp : Finset.Ioc 100 N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp]
    simp

/-! ### Elementary Mertens' First Theorem -/

/-- `S_log n = ∑_{p ≤ n, p prime} (log p / p)`. -/
def mertensS (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Iic n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

/-- Upper bound `n! ≤ n^n`. -/
private lemma factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    calc (k + 1) * k.factorial
        ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) k)
      _ = (k + 1) ^ (k + 1) := by rw [pow_succ']

/-- `log (n!) ≤ n * log n` for `n ≥ 1`. -/
private lemma log_factorial_le {n : ℕ} (_hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc Real.log (n.factorial : ℝ)
      ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos hle
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow _ _

/-- `n * log n - n ≤ log (n!)` for `n ≥ 1`, via `n^n / n! ≤ exp n`. -/
private lemma le_log_factorial {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity) (n + 1)
  have hsingle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := hsingle.trans hexp
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hmul : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) := (div_le_iff₀ hfpos).mp hle
  have hpos_pow : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (by positivity) n
  have hlog := Real.log_le_log hpos_pow hmul
  rw [Real.log_pow, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hfpos), Real.log_exp] at hlog
  linarith

/-- Helper: `¬(p ∣ m)` implies `multiplicity p m = 0` for prime `p` and `m ≠ 0`. -/
private lemma mult_eq_zero_of_not_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hnd : ¬(p ∣ m)) :
    multiplicity p m = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra h0
  have h1 : 1 ≤ multiplicity p m := Nat.one_le_iff_ne_zero.mpr h0
  have hd : p ^ 1 ∣ m := pow_dvd_iff_le_emultiplicity.mpr (by
    rw [← multiplicity_eq_emultiplicity hm]; exact_mod_cast h1)
  exact hnd (by simpa using hd)

/-- Prime factorization of `log m`: for `1 ≤ m ≤ n`,
    `log m = ∑_{p ≤ n, p prime} (multiplicity p m) * log p`. -/
private lemma log_eq_sum_multiplicity {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.log (m : ℝ) =
    ∑ p ∈ (Finset.Iic n).filter Nat.Prime, (multiplicity p m : ℝ) * Real.log (p : ℝ) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.cast_one, Real.log_one]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have h0 : multiplicity p 1 = 0 := mult_eq_zero_of_not_dvd hp_prime (by norm_num) (by
        intro hd; have := Nat.le_of_dvd (by norm_num) hd; have := hp_prime.two_le; omega)
      simp [h0]
    · obtain ⟨q, hq_prime, hqm⟩ := Nat.exists_prime_and_dvd hm1
      rcases hqm with ⟨m', rfl⟩
      have hm'_pos : 1 ≤ m' := by
        by_contra hc; push Not at hc
        have : m' = 0 := by omega
        subst this; simp at hm
      have hq_le_n : q ≤ n := le_trans (Nat.le_of_dvd (by omega) ⟨m', rfl⟩) hmn
      have hm'_lt : m' < q * m' := by
        have := hq_prime.two_le
        nlinarith
      have hm'_le_n : m' ≤ n := le_of_lt (lt_of_lt_of_le hm'_lt hmn)
      have hlog_mul : Real.log ((q * m' : ℕ) : ℝ) = Real.log (q : ℝ) + Real.log (m' : ℝ) := by
        rw [Nat.cast_mul]
        exact Real.log_mul (Nat.cast_ne_zero.mpr hq_prime.ne_zero)
          (Nat.cast_ne_zero.mpr (by omega : m' ≠ 0))
      rw [hlog_mul, ih m' hm'_lt hm'_pos hm'_le_n]
      have hq_mem : q ∈ (Finset.Iic n).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hq_le_n, hq_prime⟩
      have hadd_sum : Real.log (q : ℝ) +
          ∑ p ∈ (Finset.Iic n).filter Nat.Prime, (multiplicity p m' : ℝ) * Real.log (p : ℝ) =
          ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
            ((if p = q then (1 : ℝ) else 0) + (multiplicity p m' : ℝ)) * Real.log (p : ℝ) := by
        have hsingle : ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
            (if p = q then (1 : ℝ) else 0) * Real.log (p : ℝ) = Real.log (q : ℝ) := by
          simp [hq_mem]
        rw [← hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hadd_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hp_prime⟩
      have hm_mul : multiplicity p (q * m') = multiplicity p q + multiplicity p m' :=
        Nat.multiplicity_mul hq_prime.ne_zero (by omega)
      rw [hm_mul, Nat.cast_add]
      congr 1
      have hmult_q : multiplicity p q = if p = q then 1 else 0 := by
        split_ifs with hpq
        · subst hpq
          have hge1 : 1 ≤ multiplicity p p := by
            by_contra h0
            have := mult_eq_zero_of_not_dvd hp_prime hp_prime.ne_zero
            have hd1 : p ^ 1 ∣ p := by simp
            have hle1 : (1 : ENat) ≤ emultiplicity p p := pow_dvd_iff_le_emultiplicity.mp hd1
            rw [← multiplicity_eq_emultiplicity hp_prime.ne_zero] at hle1
            have : 1 ≤ multiplicity p p := by exact_mod_cast hle1
            omega
          have hle1 : multiplicity p p ≤ 1 := by
            by_contra hgt; push Not at hgt
            have h2 : 2 ≤ multiplicity p p := by omega
            have hd2 : p ^ 2 ∣ p := pow_dvd_iff_le_emultiplicity.mpr (by
              rw [← multiplicity_eq_emultiplicity hp_prime.ne_zero]; exact_mod_cast h2)
            have := Nat.le_of_dvd hp_prime.pos hd2
            have := hp_prime.two_le; nlinarith
          omega
        · exact mult_eq_zero_of_not_dvd hp_prime hq_prime.ne_zero
            (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hd))
      rw [hmult_q]
      split_ifs <;> simp

/-- `log (n!) = ∑_{p ≤ n, p prime} (multiplicity p n!) * log p`. -/
private lemma log_factorial_eq_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) =
    ∑ p ∈ (Finset.Iic n).filter Nat.Prime, (multiplicity p n.factorial : ℝ) * Real.log (p : ℝ) := by
  induction n with
  | zero =>
    simp [Finset.Iic_zero]
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos k).ne'),
        log_eq_sum_multiplicity (by omega) le_rfl, ih]
    have hsplit_sum :
        ∑ p ∈ (Finset.Iic k).filter Nat.Prime, (multiplicity p k.factorial : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ (Finset.Iic (k + 1)).filter Nat.Prime, (multiplicity p k.factorial : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_subset ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
        exact ⟨by omega, hp.2⟩
      · intro p hp hp_not
        rw [Finset.mem_filter, Finset.mem_Iic] at hp
        have hp_eq : p = k + 1 := by
          by_contra hne
          exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hp.2⟩)
        have hnd : ¬(p ∣ k.factorial) := by
          intro hd
          have := (hp.2.dvd_factorial).mp hd
          omega
        have h0 : multiplicity p k.factorial = 0 :=
          mult_eq_zero_of_not_dvd hp.2 (Nat.factorial_pos k).ne' hnd
        simp [h0]
    rw [hsplit_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have : Fact p.Prime := ⟨(Finset.mem_filter.mp hp).2⟩
    rw [Nat.multiplicity_mul (by omega) (Nat.factorial_pos k).ne', Nat.cast_add]
    ring

/-- Elementary bound `∑_{k=2}^n log k / (k * (k - 1)) ≤ 8`. -/
private lemma sum_log_div_sq_le_eight (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 := by
  have hlog_sqrt : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 2 * Real.sqrt x := by
    intro x hx
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have h := Real.log_le_sub_one_of_pos hs_pos
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ x)]
      rw [Real.log_pow]; norm_num
    linarith
  have hterm : ∀ k ∈ Finset.Icc 2 n,
      Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      8 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hs1 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr hkm1_pos
    have hs2 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := hlog_sqrt (k : ℝ) (by linarith)
    have hkm1_ge : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
    have hstep1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hk_pos hkm1_pos) (mul_pos hk_pos hs2)]
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (by linarith)
      calc Real.log (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ))
          ≤ (2 * Real.sqrt (k : ℝ)) * ((k : ℝ) * Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hlog_le (mul_nonneg hk_pos.le hs2.le)
        _ = 2 * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
        _ = 2 * (k : ℝ) * (k : ℝ) := by rw [hsq]
        _ ≤ 4 * ((k : ℝ) * ((k : ℝ) - 1)) := by nlinarith
    have hdiff : 1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) ≤
        1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) := by
      have hrat : (Real.sqrt (k : ℝ) - Real.sqrt ((k : ℝ) - 1)) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) = 1 := by
        have h1 := Real.mul_self_sqrt (show 0 ≤ (k : ℝ) by linarith)
        have h2 := Real.mul_self_sqrt (show 0 ≤ (k : ℝ) - 1 by linarith)
        nlinarith
      have hle_sum : Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) ≤ 2 * Real.sqrt (k : ℝ) := by
        have := Real.sqrt_le_sqrt (show (k : ℝ) - 1 ≤ (k : ℝ) by linarith)
        linarith
      have hle_prod : Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        have := Real.sqrt_le_sqrt (show (k : ℝ) - 1 ≤ (k : ℝ) by linarith)
        have h1 := Real.mul_self_sqrt (show 0 ≤ (k : ℝ) by linarith)
        nlinarith
      have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) := by linarith
      have heq : 1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
               (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) := by
        field_simp
        linarith
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
        ≤ 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) := hstep1
      _ = 8 * (1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ))) := by ring
      _ ≤ 8 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (by norm_num)
  have hsum_le : ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      8 * ∑ k ∈ Finset.Icc 2 n, (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have htel : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 2 m, (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) =
      1 - 1 / Real.sqrt (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hins : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), ih]
      push_cast; simp only [add_sub_cancel_right]; ring
  by_cases hn1 : 1 ≤ n
  · rw [htel n hn1] at hsum_le
    have hnn : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by positivity
    linarith
  · have : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]; simp

/-- Mertens' First Theorem with explicit constant `9`:
    `|∑_{p ≤ n, p prime} (log p / p) - log n| ≤ 9` for all `n ≥ 1`. -/
theorem mertens_first {n : ℕ} (hn : 1 ≤ n) :
    |mertensS n - Real.log (n : ℝ)| ≤ 9 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Lower and upper Legendre bounds on `multiplicity p n.factorial` for each prime `p ≤ n`
  have hmult_lo : ∀ p ∈ (Finset.Iic n).filter Nat.Prime,
      (n : ℝ) / (p : ℝ) - 1 ≤ (multiplicity p n.factorial : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have : Fact p.Prime := ⟨hp_prime⟩
    have hnb : Nat.log p n < n + 1 :=
      lt_of_le_of_lt (Nat.log_le_self p n) (Nat.lt_succ_self n)
    have hleg := multiplicity_factorial (p := p) (n := n) hnb
    have hk1 : n / p ≤ multiplicity p n.factorial := by
      rw [hleg]
      have hmem : 1 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa using Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    have hdiv_lo : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hdm : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod n p).symm
      have hlt : ((n % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt n hp_prime.pos
      rw [sub_le_iff_le_add]
      have : (n : ℝ) / (p : ℝ) = ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) / (p : ℝ) := by
        rw [hdm]; field_simp
      rw [this]
      have : ((n % p : ℕ) : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hlt.le
      linarith
    have hcast : ((n / p : ℕ) : ℝ) ≤ (multiplicity p n.factorial : ℝ) := by exact_mod_cast hk1
    linarith
  have hmult_hi : ∀ p ∈ (Finset.Iic n).filter Nat.Prime,
      (multiplicity p n.factorial : ℝ) ≤ (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have : Fact p.Prime := ⟨hp_prime⟩
    have hnb : Nat.log p n < n + 1 :=
      lt_of_le_of_lt (Nat.log_le_self p n) (Nat.lt_succ_self n)
    have hleg := multiplicity_factorial (p := p) (n := n) hnb
    have hsum_le : (multiplicity p n.factorial : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 (n + 1), (n : ℝ) * ((1 / (p : ℝ)) ^ i) := by
      rw [hleg, Nat.cast_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [one_div_pow, mul_one_div]
      exact_mod_cast Nat.cast_div_le (α := ℝ)
    have hgeo : ∑ i ∈ Finset.Ico 1 (n + 1), (1 / (p : ℝ)) ^ i ≤
        1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      set r : ℝ := 1 / (p : ℝ)
      have hr_pos : 0 < r := by positivity
      have hr_lt : r < 1 := by simp [r]; rw [inv_lt_one_iff₀]; right; linarith
      have hgeom : ∑ i ∈ Finset.Ico 1 (n + 1), r ^ i =
          r * ∑ j ∈ Finset.range n, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
        · intro i1 hi1 i2 hi2 heq
          simp only [Finset.mem_Ico] at hi1 hi2; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi
          have : i = (i - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
      rw [hgeom, geom_sum_eq (ne_of_lt hr_lt)]
      have hfrac : (r ^ n - 1) / (r - 1) ≤ 1 / (1 - r) := by
        rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
          have hne : r - 1 ≠ 0 := by linarith
          have hne' : 1 - r ≠ 0 := by linarith
          field_simp; ring]
        gcongr
        exact sub_le_self 1 (pow_nonneg hr_pos.le n)
      calc r * ((r ^ n - 1) / (r - 1))
          ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hfrac hr_pos.le
        _ = 1 / ((p : ℝ) - 1) := by
            simp only [r]
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp
        _ = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp; ring
    rw [← Finset.mul_sum] at hsum_le
    calc (multiplicity p n.factorial : ℝ)
        ≤ (n : ℝ) * ∑ i ∈ Finset.Ico 1 (n + 1), (1 / (p : ℝ)) ^ i := hsum_le
      _ ≤ (n : ℝ) * (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hgeo hn_pos.le
      _ = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
  -- Lower bound on `mertensS n`: `log n - 9 ≤ mertensS n`
  have hS_lo : Real.log (n : ℝ) - 9 ≤ mertensS n := by
    have hlog_sum := log_factorial_eq_sum n
    have hhi : Real.log (n.factorial : ℝ) ≤
        (n : ℝ) * mertensS n + (n : ℝ) * ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hlog_sum]
      unfold mertensS
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by
        have := (Finset.mem_filter.mp hp).2.two_le; exact_mod_cast (by omega : 1 ≤ p))
      have hm := mul_le_mul_of_nonneg_right (hmult_hi p hp) hlog_nn
      have hrew : ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) =
          (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
          (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
      linarith
    have hsub_err : ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_Iic] at hp
        exact Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
      · intro k hk _
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    have herr8 : ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 :=
      hsub_err.trans (sum_log_div_sq_le_eight n)
    have hlf := le_log_factorial hn
    nlinarith
  -- Upper bound on `mertensS n`: `mertensS n ≤ log n + 9` (via Chebyshev `θ n ≤ log 4 * n`)
  have hS_hi : mertensS n ≤ Real.log (n : ℝ) + 9 := by
    have hlog_sum := log_factorial_eq_sum n
    have hlo : (n : ℝ) * mertensS n -
        ∑ p ∈ (Finset.Iic n).filter Nat.Prime, Real.log (p : ℝ) ≤
        Real.log (n.factorial : ℝ) := by
      rw [hlog_sum]
      unfold mertensS
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by
        have := (Finset.mem_filter.mp hp).2.two_le; exact_mod_cast (by omega : 1 ≤ p))
      have hm := mul_le_mul_of_nonneg_right (hmult_lo p hp) hlog_nn
      have hrew : ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
          (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) := by ring
      linarith
    have htheta_eq : ∑ p ∈ (Finset.Iic n).filter Nat.Prime, Real.log (p : ℝ) =
        Chebyshev.theta (n : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc]
      have heq_set : (Finset.Iic n).filter Nat.Prime = (Finset.Icc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime := by
        ext p; simp [Nat.floor_natCast]
      rw [heq_set]
    have htheta : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have huf := log_factorial_le hn
    nlinarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Discrete Abel summation on `(A, B]`. -/
private lemma abel_sum_Ioc (S f : ℕ → ℝ) {A B : ℕ} (hAB : A < B) :
    ∑ k ∈ Finset.Ioc A B, (S k - S (k - 1)) * f k =
    S B * f B - S A * f (A + 1) +
    ∑ k ∈ Finset.Ioc A (B - 1), S k * (f k - f (k + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp; ring
  | succ m hm ih =>
    have hIoc1 : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIoc2 : Finset.Ioc A m = insert m (Finset.Ioc A (m - 1)) := by
      have hm1 : 1 ≤ m := by omega
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc1, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    rw [hIoc2, Finset.sum_insert (by simp; omega)]
    ring

/-- Explicit Mertens' Second Theorem on `(A, B]` for all `2 ≤ A < B`:
    `∑_{A < p ≤ B, p prime} 1/p ≤ log (log B / log A) + 27 / log A`. -/
theorem mertens_interval_bound {A B : ℕ} (hA : 2 ≤ A) (hAB : A < B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (p : ℝ)) ≤
    Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + 27 / Real.log (A : ℝ) := by
  let f : ℕ → ℝ := fun k => 1 / Real.log (k : ℝ)
  have hlogA_pos : 0 < Real.log (A : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlog_pos : ∀ k : ℕ, A ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hstep : ∀ k ∈ Finset.Ioc A B,
      (mertensS k - mertensS (k - 1)) * f k = if k.Prime then 1 / (k : ℝ) else 0 := by
    intro k hk
    have hk_gt : A < k := (Finset.mem_Ioc.mp hk).1
    have hdiff : mertensS k - mertensS (k - 1) =
        if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
      unfold mertensS
      have hset : Finset.Iic k = insert k (Finset.Iic (k - 1)) := by
        ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [hset, Finset.filter_insert]
      split_ifs with hkp
      · rw [Finset.sum_insert (by simp; omega)]; ring
      · ring
    rw [hdiff]
    split_ifs with hkp
    · simp only [f]
      have hl : Real.log (k : ℝ) ≠ 0 := (hlog_pos k (by omega)).ne'
      field_simp
    · simp
  have hlhs : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (p : ℝ)) =
      ∑ k ∈ Finset.Ioc A B, (mertensS k - mertensS (k - 1)) * f k := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k hk => (hstep k hk).symm
  rw [hlhs, abel_sum_Ioc mertensS f hAB]
  -- Bound each term using `mertens_first`: `|mertensS k - log k| ≤ 9`
  have hlog_step : ∀ k : ℕ, A ≤ k →
      Real.log (k : ℝ) * (f k - f (k + 1)) ≤
      Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log (k : ℝ)) := by
    intro k hk
    have h1 : 0 < Real.log (k : ℝ) := hlog_pos k hk
    have h2 : 0 < Real.log ((k : ℝ) + 1) := by
      have := hlog_pos (k + 1) (by omega); push_cast at this; exact this
    have hu : 0 < Real.log (k : ℝ) / Real.log ((k : ℝ) + 1) := div_pos h1 h2
    have hlog := Real.log_le_sub_one_of_pos hu
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    have hrew : Real.log (k : ℝ) * (f k - f (k + 1)) =
        1 - Real.log (k : ℝ) / Real.log ((k : ℝ) + 1) := by
      simp only [f]; push_cast
      have h1ne : Real.log (k : ℝ) ≠ 0 := h1.ne'
      field_simp
    linarith
  have hsum_main :
      ∑ k ∈ Finset.Ioc A (B - 1), mertensS k * (f k - f (k + 1)) ≤
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ))) +
      9 * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) := by
    have htel_ll : ∀ m : ℕ, A + 1 ≤ m →
        ∑ k ∈ Finset.Ioc A (m - 1),
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
        Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have hIoc : Finset.Ioc A j = insert j (Finset.Ioc A (j - 1)) := by
          have hj1 : 1 ≤ j := by omega
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        simp only [Nat.add_sub_cancel]
        rw [hIoc, Finset.sum_insert (by simp; omega), ih]
        ring
    have htel_inv : ∀ m : ℕ, A + 1 ≤ m →
        ∑ k ∈ Finset.Ioc A (m - 1), (f k - f (k + 1)) =
        f (A + 1) - f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have hIoc : Finset.Ioc A j = insert j (Finset.Ioc A (j - 1)) := by
          have hj1 : 1 ≤ j := by omega
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        simp only [Nat.add_sub_cancel]
        rw [hIoc, Finset.sum_insert (by simp; omega), ih]
        ring
    have hbound : ∑ k ∈ Finset.Ioc A (B - 1), mertensS k * (f k - f (k + 1)) ≤
        ∑ k ∈ Finset.Ioc A (B - 1),
          ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
           9 * (f k - f (k + 1))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkA : A ≤ k := le_of_lt (Finset.mem_Ioc.mp hk).1
      have hfd_nn : 0 ≤ f k - f (k + 1) := by
        simp only [f]
        have h1 : 0 < Real.log (k : ℝ) := hlog_pos k hkA
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
        exact sub_nonneg.mpr (by gcongr)
      have hSk : mertensS k ≤ Real.log (k : ℝ) + 9 := by
        have := (abs_le.mp (mertens_first (by omega : 1 ≤ k))).2
        linarith
      have hmul := mul_le_mul_of_nonneg_right hSk hfd_nn
      have hs := hlog_step k hkA
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl] at hs
      have hdist : (Real.log (k : ℝ) + 9) * (f k - f (k + 1)) =
          Real.log (k : ℝ) * (f k - f (k + 1)) + 9 * (f k - f (k + 1)) := by ring
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        htel_ll B (by omega), htel_inv B (by omega)] at hbound
    exact hbound
  -- Boundary terms
  have hB_hi : mertensS B * f B ≤ 1 + 9 / Real.log (B : ℝ) := by
    have hSB : mertensS B ≤ Real.log (B : ℝ) + 9 := by
      have := (abs_le.mp (mertens_first (by omega : 1 ≤ B))).2; linarith
    have hfB_nn : 0 ≤ f B := div_nonneg (by norm_num) (hlog_pos B (by omega)).le
    have hmul := mul_le_mul_of_nonneg_right hSB hfB_nn
    have hrew : (Real.log (B : ℝ) + 9) * f B = 1 + 9 / Real.log (B : ℝ) := by
      simp only [f]; field_simp [(hlog_pos B (by omega)).ne']
    linarith
  have hA_lo : Real.log (A : ℝ) / Real.log ((A + 1 : ℕ) : ℝ) - 9 / Real.log ((A + 1 : ℕ) : ℝ) ≤
      mertensS A * f (A + 1) := by
    have hSA : Real.log (A : ℝ) - 9 ≤ mertensS A := by
      have := (abs_le.mp (mertens_first (by omega : 1 ≤ A))).1; linarith
    have hfA_nn : 0 ≤ f (A + 1) := div_nonneg (by norm_num) (hlog_pos (A + 1) (by omega)).le
    have hmul := mul_le_mul_of_nonneg_right hSA hfA_nn
    have hrew : (Real.log (A : ℝ) - 9) * f (A + 1) =
        Real.log (A : ℝ) / Real.log ((A + 1 : ℕ) : ℝ) - 9 / Real.log ((A + 1 : ℕ) : ℝ) := by
      simp only [f]; ring
    linarith
  have hA_step := hlog_step A le_rfl
  rw [show (A : ℝ) + 1 = ((A + 1 : ℕ) : ℝ) by push_cast; rfl] at hA_step
  have h1_sub : 1 - Real.log (A : ℝ) / Real.log ((A + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log ((A + 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) := by
    have hrew : Real.log (A : ℝ) * (f A - f (A + 1)) =
        1 - Real.log (A : ℝ) / Real.log ((A + 1 : ℕ) : ℝ) := by
      simp only [f]; field_simp [hlogA_pos.ne']
    linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) := hlog_pos B (by omega)
  have hlogA1_pos : 0 < Real.log ((A + 1 : ℕ) : ℝ) := hlog_pos (A + 1) (by omega)
  have hlogA_le_A1 : Real.log (A : ℝ) ≤ Real.log ((A + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ A)
  have herr_A1 : 9 / Real.log ((A + 1 : ℕ) : ℝ) ≤ 9 / Real.log (A : ℝ) := by gcongr
  have herr_B : 9 / Real.log (B : ℝ) ≤ 9 / Real.log (A : ℝ) := by
    have : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hAB.le)
    gcongr
  have hlog_div : Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) =
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) :=
    (Real.log_div hlogB_pos.ne' hlogA_pos.ne').symm
  have h9B_cancel : 9 * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) +
      9 / Real.log (B : ℝ) = 9 / Real.log ((A + 1 : ℕ) : ℝ) := by ring
  have h9A_nn : 0 ≤ 9 / Real.log (A : ℝ) := by positivity
  have h27 : 27 / Real.log (A : ℝ) = 3 * (9 / Real.log (A : ℝ)) := by ring
  linarith

/-- Mertens' second theorem on power intervals `(T^α, T^β]`:
    for any `0 < α < β` and `ε > 0`, eventually `∑_{T^α < p ≤ T^β} 1/p ≤ log (β / α) + ε`. -/
theorem mertens_interval_le {α β ε : ℝ} (hα : 0 < α) (hαβ : α < β) (hε : 0 < ε) :
    ∃ T0 : ℝ, ∀ T : ℝ, T0 ≤ T →
      ∑ p ∈ (Finset.Ioc ⌊T ^ α⌋₊ ⌊T ^ β⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (β / α) + ε := by
  have hβ : 0 < β := lt_trans hα hαβ
  -- Choose `δ > 0` so `β / (α - δ) ≤ (β / α) * exp(ε / 2)`
  let L0 : ℝ := max 4 (max (2 * Real.log 2 / α) (max (108 / (α * ε)) (2 * Real.log 2 / (α * (1 - Real.exp (-(ε / 2)))))))
  refine ⟨Real.exp L0, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlogT : L0 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos L0) hT
    rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlogT)
  have hL_a : 2 * Real.log 2 / α ≤ Real.log T :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlogT
  have hL_b : 108 / (α * ε) ≤ Real.log T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogT
  have h1e_pos : 0 < 1 - Real.exp (-(ε / 2)) := by
    have : Real.exp (-(ε / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hL_c : 2 * Real.log 2 / (α * (1 - Real.exp (-(ε / 2)))) ≤ Real.log T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogT
  -- Lower bound `A = ⌊T^α⌋₊ ≥ 2` and `log A ≥ (α / 2) * log T` and `log A ≥ α * log T - log 2`
  set A : ℕ := ⌊T ^ α⌋₊
  set B : ℕ := ⌊T ^ β⌋₊
  have hTa_ge2 : (2 : ℝ) ≤ T ^ α := by
    have : Real.log 2 ≤ α * Real.log T := by
      have := (div_le_iff₀ hα).mp hL_a
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have hlog_eq : Real.log (T ^ α) = α * Real.log T := Real.log_rpow hT_pos α
    rw [← Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hT_pos α), hlog_eq]
    exact this
  have hA2 : 2 ≤ A := Nat.le_floor hTa_ge2
  have hA_ge_half : T ^ α / 2 ≤ (A : ℝ) := by
    have h1 : T ^ α - 1 < (A : ℝ) := Nat.sub_one_lt_floor (T ^ α)
    linarith
  have hlogA_lo : α * Real.log T - Real.log 2 ≤ Real.log (A : ℝ) := by
    have := Real.log_le_log (by positivity) hA_ge_half
    rw [Real.log_div (Real.rpow_pos_of_pos hT_pos α).ne' (by norm_num),
        Real.log_rpow hT_pos α] at this
    exact this
  have hlogA_half : (α / 2) * Real.log T ≤ Real.log (A : ℝ) := by
    have : Real.log 2 ≤ (α / 2) * Real.log T := by
      have := (div_le_iff₀ hα).mp hL_a; linarith
    linarith
  have hlogA_pos : 0 < Real.log (A : ℝ) := by nlinarith
  have hlogB_hi : Real.log (B : ℝ) ≤ β * Real.log T := by
    have hB_le : (B : ℝ) ≤ T ^ β := Nat.floor_le (Real.rpow_pos_of_pos hT_pos β).le
    by_cases hB0 : B = 0
    · simp [hB0]; exact mul_nonneg hβ.le hlogT_pos.le
    · have := Real.log_le_log (by positivity : (0 : ℝ) < (B : ℝ)) hB_le
      rwa [Real.log_rpow hT_pos β] at this
  by_cases hAB : A < B
  · have hm := mertens_interval_bound hA2 hAB
    have herr : 27 / Real.log (A : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hlogA_pos]
      have h1 : 108 ≤ Real.log T * (α * ε) := (div_le_iff₀ (mul_pos hα hε)).mp hL_b
      nlinarith
    have hratio : Real.log (B : ℝ) / Real.log (A : ℝ) ≤ (β / α) * Real.exp (ε / 2) := by
      have hlow_r : α * Real.exp (-(ε / 2)) * Real.log T ≤ Real.log (A : ℝ) := by
        have h1 : 2 * Real.log 2 ≤ Real.log T * (α * (1 - Real.exp (-(ε / 2)))) :=
          (div_le_iff₀ (mul_pos hα h1e_pos)).mp hL_c
        have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        nlinarith
      have hlow_pos : 0 < α * Real.exp (-(ε / 2)) * Real.log T := by positivity
      calc Real.log (B : ℝ) / Real.log (A : ℝ)
          ≤ (β * Real.log T) / (α * Real.exp (-(ε / 2)) * Real.log T) :=
            div_le_div₀ (by positivity) hlogB_hi hlow_pos hlow_r
        _ = (β / α) * Real.exp (ε / 2) := by
            rw [Real.exp_neg]
            have := hlogT_pos.ne'
            have := hα.ne'
            have := (Real.exp_pos (ε / 2)).ne'
            field_simp
    have hlog_ratio : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
        Real.log (β / α) + ε / 2 := by
      have hB_pos : 0 < Real.log (B : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < B))
      have := Real.log_le_log (div_pos hB_pos hlogA_pos) hratio
      rw [Real.log_mul (div_pos hβ hα).ne' (Real.exp_ne_zero _), Real.log_exp] at this
      exact this
    linarith
  · have hemp : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp]
    simp
    have : 0 ≤ Real.log (β / α) := Real.log_nonneg ((one_le_div hα).mpr hαβ.le)
    linarith

/-- Mertens' second theorem on `(T^{1/3}, 64√T]`:
    eventually `∑_{T^{1/3} < p ≤ 64√T} 1/p ≤ log (3 / 2) + ε`. -/
theorem mertens_regime_c_le {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℝ, ∀ T : ℝ, T0 ≤ T →
      ∑ p ∈ (Finset.Ioc ⌊T ^ ((1 : ℝ) / 3)⌋₊ ⌊64 * Real.sqrt T⌋₊).filter Nat.Prime,
        (1 / (p : ℝ)) ≤
      Real.log ((3 : ℝ) / 2) + ε := by
  -- Use `64 * √T ≤ T ^ β` for `β = (1/2) * exp(ε/4)` once `T` is large enough!
  let β : ℝ := (1 / 2 : ℝ) * Real.exp (ε / 4)
  have hβ_gt : (1 / 2 : ℝ) < β := by
    have : 1 < Real.exp (ε / 4) := Real.one_lt_exp_iff.mpr (by linarith)
    dsimp only [β]
    linarith
  obtain ⟨T1, hT1⟩ := mertens_interval_le (α := (1 : ℝ) / 3) (β := β) (ε := ε / 2)
    (by norm_num) (by linarith) (by linarith)
  let δ : ℝ := β - 1 / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  refine ⟨max T1 (Real.exp (Real.log 64 / δ)), fun T hT => ?_⟩
  have hT_ge1 : T1 ≤ T := (le_max_left _ _).trans hT
  have hT_ge2 : Real.exp (Real.log 64 / δ) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_ge2
  have hlogT : Real.log 64 / δ ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos _) hT_ge2
    rwa [Real.log_exp] at this
  have h64_le : 64 * Real.sqrt T ≤ T ^ β := by
    rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hT_pos β)]
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hT_pos).ne',
        Real.log_sqrt hT_pos.le, Real.log_rpow hT_pos β]
    have hmul : Real.log 64 ≤ Real.log T * δ := (div_le_iff₀ hδ_pos).mp hlogT
    dsimp only [δ] at hmul
    linarith
  have hsub : Finset.Ioc ⌊T ^ ((1 : ℝ) / 3)⌋₊ ⌊64 * Real.sqrt T⌋₊ ⊆
      Finset.Ioc ⌊T ^ ((1 : ℝ) / 3)⌋₊ ⌊T ^ β⌋₊ :=
    Finset.Ioc_subset_Ioc_right (Nat.floor_mono h64_le)
  have hsum_le :
      ∑ p ∈ (Finset.Ioc ⌊T ^ ((1 : ℝ) / 3)⌋₊ ⌊64 * Real.sqrt T⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc ⌊T ^ ((1 : ℝ) / 3)⌋₊ ⌊T ^ β⌋₊).filter Nat.Prime, (1 / (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
      (fun _ _ _ => by positivity)
  have hlog_eq : Real.log (β / ((1 : ℝ) / 3)) = Real.log ((3 : ℝ) / 2) + ε / 4 := by
    have heq : β / ((1 : ℝ) / 3) = ((3 : ℝ) / 2) * Real.exp (ε / 4) := by
      simp only [β]; ring
    rw [heq, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  have h1 := hT1 T hT_ge1
  linarith

/-- Mertens' theorem in arithmetic progressions mod `11`:
    for `a ∈ {1, 10}` and any `ε > 0`, eventually
    `∑_{64√T ≤ p ≤ 22T, p % 11 = a} 1/p ≤ (1 / 10) * log 2 + ε`.

    Isolated stub for Phase B (requires Dirichlet L-function quantitative bounds mod 11). -/
theorem mertens_ap_mod11_le {a : ℕ} (ha : a = 1 ∨ a = 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℝ, ∀ T : ℝ, T0 ≤ T →
      ∑ p ∈ (Finset.Icc ⌈64 * Real.sqrt T⌉₊ ⌊22 * T⌋₊).filter (fun p => p.Prime ∧ p % 11 = a),
        (1 / (p : ℝ)) ≤
      (1 / 10 : ℝ) * Real.log 2 + ε := by
  sorry

end

end Erdos727
