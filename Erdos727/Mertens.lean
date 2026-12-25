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
import Erdos727.ExponentialSums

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

/-! ### Elementary Mertens' Theorem in Arithmetic Progressions mod `11` -/

/-- Discrete logarithm base `2` modulo `11` (`2^k ≡ r mod 11`, mapping `0` to `0`). -/
private def dlog11 (r : ℕ) : ℕ :=
  match r % 11 with
  | 1 => 0 | 2 => 1 | 4 => 2 | 8 => 3 | 5 => 4
  | 10 => 5 | 9 => 6 | 7 => 7 | 3 => 8 | 6 => 9
  | _ => 0

private lemma dlog11_mod (r : ℕ) : dlog11 (r % 11) = dlog11 r := by
  unfold dlog11; rw [Nat.mod_mod]

private lemma dlog11_lt_ten (r : ℕ) : dlog11 r < 10 := by
  unfold dlog11
  split <;> omega

private lemma dlog11_mul_fin :
    ∀ r s : Fin 11, r.val ≠ 0 → s.val ≠ 0 →
      (r.val * s.val) % 11 ≠ 0 ∧ dlog11 (r.val * s.val) % 10 = (dlog11 r.val + dlog11 s.val) % 10 := by
  decide

private lemma dlog11_inj_fin :
    ∀ r a : Fin 11, r.val ≠ 0 → a.val ≠ 0 → (dlog11 r.val = dlog11 a.val ↔ r.val = a.val) := by
  decide

private lemma dlog11_pow2_fin :
    ∀ k : Fin 10, dlog11 (2 ^ k.val % 11) = k.val ∧ (2 ^ k.val % 11) ∈ Finset.Icc 1 10 := by
  decide

private lemma pow2_dlog11_fin :
    ∀ r : Fin 11, r.val ≠ 0 → 2 ^ (dlog11 r.val) % 11 = r.val := by
  decide

/-- Explicit Dirichlet character `χ_j` modulo `11` (`0 ≤ j < 10`). -/
private noncomputable def chi11 (j n : ℕ) : ℂ :=
  if n % 11 = 0 then 0 else eReal ((j : ℝ) * (dlog11 n : ℝ) / 10)

private lemma chi11_mod (j n : ℕ) : chi11 j (n % 11) = chi11 j n := by
  unfold chi11; rw [Nat.mod_mod, dlog11_mod]

private lemma chi11_period (j n : ℕ) : chi11 j (n + 11) = chi11 j n := by
  rw [← chi11_mod, Nat.add_mod_right, chi11_mod]

private lemma chi11_zero (j n : ℕ) (h : n % 11 = 0) : chi11 j n = 0 := by
  simp [chi11, h]

private lemma chi11_principal (n : ℕ) : chi11 0 n = if n % 11 = 0 then 0 else 1 := by
  unfold chi11; split_ifs <;> simp [eReal]

private lemma norm_chi11_le (j n : ℕ) : ‖chi11 j n‖ ≤ 1 := by
  unfold chi11; split_ifs
  · simp
  · rw [norm_eReal]

private lemma chi11_mul (j a b : ℕ) : chi11 j (a * b) = chi11 j a * chi11 j b := by
  rw [← chi11_mod j (a * b), Nat.mul_mod, chi11_mod, ← chi11_mod j a, ← chi11_mod j b]
  set r : ℕ := a % 11
  set s : ℕ := b % 11
  have hr_lt : r < 11 := Nat.mod_lt a (by norm_num)
  have hs_lt : s < 11 := Nat.mod_lt b (by norm_num)
  by_cases hr0 : r = 0
  · simp [chi11, hr0]
  · by_cases hs0 : s = 0
    · simp [chi11, hs0]
    · obtain ⟨hnez, hlog⟩ := dlog11_mul_fin ⟨r, hr_lt⟩ ⟨s, hs_lt⟩ hr0 hs0
      have hr_mod : r % 11 = r := Nat.mod_eq_of_lt hr_lt
      have hs_mod : s % 11 = s := Nat.mod_eq_of_lt hs_lt
      simp only [chi11, hnez, hr_mod, hr0, hs_mod, hs0, ↓reduceIte]
      rw [← eReal_add]
      have hlr : dlog11 (r * s) < 10 := dlog11_lt_ten (r * s)
      have h1 : dlog11 r < 10 := dlog11_lt_ten r
      have h2 : dlog11 s < 10 := dlog11_lt_ten s
      have hdvd : (10 : ℤ) ∣ (dlog11 (r * s) : ℤ) - ((dlog11 r : ℤ) + (dlog11 s : ℤ)) := by
        have hdm1 := Nat.div_add_mod (dlog11 (r * s)) 10
        have hdm2 := Nat.div_add_mod (dlog11 r + dlog11 s) 10
        have hmod : dlog11 (r * s) % 10 = (dlog11 r + dlog11 s) % 10 := hlog
        refine ⟨((dlog11 (r * s) / 10 : ℕ) : ℤ) - (((dlog11 r + dlog11 s) / 10 : ℕ) : ℤ), by omega⟩
      rcases hdvd with ⟨q, hq⟩
      have harg : (j : ℝ) * (dlog11 (r * s) : ℝ) / 10 =
          ((j : ℝ) * (dlog11 r : ℝ) / 10 + (j : ℝ) * (dlog11 s : ℝ) / 10) +
          (((j : ℤ) * q : ℤ) : ℝ) := by
        have hq_r : (dlog11 (r * s) : ℝ) - ((dlog11 r : ℝ) + (dlog11 s : ℝ)) = 10 * (q : ℝ) := by
          exact_mod_cast hq
        rw [Int.cast_mul, Int.cast_natCast]
        have hmul := congrArg (fun t : ℝ => (j : ℝ) * t / 10) hq_r
        linarith
      rw [harg, eReal_add_int]

private lemma sum_chi11_period {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) :
    ∑ r ∈ Finset.Icc 1 10, chi11 j r = 0 := by
  have hbij : ∑ r ∈ Finset.Icc 1 10, chi11 j r =
      ∑ k ∈ Finset.range 10, eMod 10 ((j : ℤ) * (k : ℤ)) := by
    refine Finset.sum_bij (fun r _ => dlog11 r) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (dlog11_lt_ten r)
    · intro r1 hr1 r2 hr2 heq
      rcases Finset.mem_Icc.mp hr1 with ⟨h1l, h1u⟩
      rcases Finset.mem_Icc.mp hr2 with ⟨h2l, h2u⟩
      have hfin := (dlog11_inj_fin ⟨r1, by omega⟩ ⟨r2, by omega⟩
        (by dsimp only; omega) (by dsimp only; omega)).mp heq
      exact hfin
    · intro k hk
      have hk_lt : k < 10 := Finset.mem_range.mp hk
      obtain ⟨hlog, hmem⟩ := dlog11_pow2_fin ⟨k, hk_lt⟩
      exact ⟨2 ^ k % 11, hmem, hlog⟩
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hl, hu⟩
      have hnez : r % 11 ≠ 0 := by omega
      simp only [chi11, hnez, ↓reduceIte, eMod]
      refine congrArg eReal ?_
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]; ring
  rw [hbij, sum_eMod_fin (by norm_num : 0 < 10)]
  have hnd : ¬((10 : ℤ) ∣ (j : ℤ)) := by
    rintro ⟨q, hq⟩; omega
  simp [hnd]

private lemma chi11_partial_sum_eq_mod {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, chi11 j k = ∑ r ∈ Finset.Icc 1 (N % 11), chi11 j r := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hlt : N < 11
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : 11 ≤ N := by omega
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 (N - 11) ∪ Finset.Icc (N - 10) N := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (N - 11)) (Finset.Icc (N - 10) N) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hblock : ∑ k ∈ Finset.Icc (N - 10) N, chi11 j k = 0 := by
        have hbij : ∑ k ∈ Finset.Icc (N - 10) N, chi11 j k =
            ∑ r ∈ Finset.Icc 1 11, chi11 j r := by
          refine Finset.sum_bij (fun k _ => (k - 1) % 11 + 1) ?_ ?_ ?_ ?_
          · intro k _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k1 hk1 k2 hk2 heq
            rcases Finset.mem_Icc.mp hk1 with ⟨_, _⟩
            rcases Finset.mem_Icc.mp hk2 with ⟨_, _⟩
            omega
          · intro r hr
            rcases Finset.mem_Icc.mp hr with ⟨hr1, hr11⟩
            set base := N - 10
            have hoff : ∃ t < 11, ((base + t) - 1) % 11 + 1 = r := by
              refine ⟨(r + 10 - (base - 1) % 11) % 11, Nat.mod_lt _ (by norm_num), ?_⟩
              omega
            rcases hoff with ⟨t, ht, hteq⟩
            exact ⟨base + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hteq⟩
          · intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
            rw [← chi11_mod j k, ← chi11_mod j ((k - 1) % 11 + 1)]
            congr 1; omega
        rw [hbij]
        have h11 : Finset.Icc 1 11 = insert 11 (Finset.Icc 1 10) := by decide
        rw [h11, Finset.sum_insert (by decide), chi11_zero j 11 (by norm_num), zero_add,
            sum_chi11_period hj1 hj9]
      rw [hblock, add_zero, ih (N - 11) (by omega)]
      have hmod : (N - 11) % 11 = N % 11 := by
        have h := Nat.add_mod_right (N - 11) 11
        rw [Nat.sub_add_cancel hge] at h
        exact h.symm
      rw [hmod]

private lemma chi11_partial_sum_le {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, chi11 j k‖ ≤ 10 := by
  rw [chi11_partial_sum_eq_mod hj1 hj9 N]
  calc ‖∑ r ∈ Finset.Icc 1 (N % 11), chi11 j r‖
      ≤ ∑ r ∈ Finset.Icc 1 (N % 11), ‖chi11 j r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.Icc 1 (N % 11), (1 : ℝ) := Finset.sum_le_sum fun r _ => norm_chi11_le j r
    _ = ((N % 11 : ℕ) : ℝ) := by simp
    _ ≤ 10 := by exact_mod_cast (show N % 11 ≤ 10 by omega)

private lemma chi11_orthog {a n : ℕ} (ha1 : 1 ≤ a) (ha10 : a ≤ 10) :
    ∑ j ∈ Finset.range 10, star (chi11 j a) * chi11 j n =
    if n % 11 = a then (10 : ℂ) else 0 := by
  by_cases hn0 : n % 11 = 0
  · have hne : n % 11 ≠ a := by omega
    simp [chi11_zero _ _ hn0, hne]
  · have ha0 : a % 11 ≠ 0 := by omega
    have hterm : ∀ j : ℕ, star (chi11 j a) * chi11 j n =
        eMod 10 (((dlog11 n : ℤ) - (dlog11 a : ℤ)) * (j : ℤ)) := by
      intro j
      simp only [chi11, ha0, hn0, ↓reduceIte, star_eReal, eMod]
      rw [← eReal_add]
      refine congrArg eReal ?_
      rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), sum_eMod_fin (by norm_num : 0 < 10)]
    have hdiv_iff : ((10 : ℤ) ∣ ((dlog11 n : ℤ) - (dlog11 a : ℤ))) ↔ n % 11 = a := by
      have h1 : dlog11 n < 10 := dlog11_lt_ten n
      have h2 : dlog11 a < 10 := dlog11_lt_ten a
      constructor
      · rintro ⟨q, hq⟩
        have hq0 : q = 0 := by omega
        subst hq0
        have heq : dlog11 (n % 11) = dlog11 a := by rw [dlog11_mod]; omega
        exact (dlog11_inj_fin ⟨n % 11, Nat.mod_lt n (by norm_num)⟩ ⟨a, by omega⟩
          hn0 (by dsimp only; omega)).mp heq
      · intro hna
        have heq : dlog11 n = dlog11 a := by rw [← dlog11_mod n, hna]
        exact ⟨0, by omega⟩
    simp [hdiv_iff]

/-! ### Reusable Finite Abel Summation Bounds -/

private lemma abel_sum_Icc_complex (c : ℕ → ℂ) (f : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, c n * (f n : ℂ) =
    (∑ k ∈ Finset.Icc 1 b, c k) * (f b : ℂ) -
    (∑ k ∈ Finset.Icc 1 (a - 1), c k) * (f a : ℂ) +
    ∑ n ∈ Finset.Icc a (b - 1),
      (∑ k ∈ Finset.Icc 1 n, c k) * ((f n - f (n + 1) : ℝ) : ℂ) := by
  let A : ℕ → ℂ := fun m => ∑ k ∈ Finset.Icc 1 m, c k
  have hdiff : ∀ n : ℕ, 1 ≤ n → c n = A n - A (n - 1) := by
    intro n hn
    dsimp only [A]
    have hins : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp; omega)]; ring
  change ∑ n ∈ Finset.Icc a b, c n * (f n : ℂ) =
    A b * (f b : ℂ) - A (a - 1) * (f a : ℂ) +
    ∑ n ∈ Finset.Icc a (b - 1), A n * ((f n - f (n + 1) : ℝ) : ℂ)
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hemp : Finset.Icc a (a - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, add_zero, hdiff a ha]; ring
  | succ m hm ih =>
    have hins1 : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hins2 : Finset.Icc a m = insert m (Finset.Icc a (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins1, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel,
        hins2, Finset.sum_insert (by simp; omega), hdiff (m + 1) (by omega), Nat.add_sub_cancel]
    push_cast; ring

private lemma abel_sum_Icc_real (c f : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, c n * f n =
    (∑ k ∈ Finset.Icc 1 b, c k) * f b -
    (∑ k ∈ Finset.Icc 1 (a - 1), c k) * f a +
    ∑ n ∈ Finset.Icc a (b - 1), (∑ k ∈ Finset.Icc 1 n, c k) * (f n - f (n + 1)) := by
  let A : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, c k
  have hdiff : ∀ n : ℕ, 1 ≤ n → c n = A n - A (n - 1) := by
    intro n hn
    dsimp only [A]
    have hins : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp; omega)]; ring
  change ∑ n ∈ Finset.Icc a b, c n * f n =
    A b * f b - A (a - 1) * f a +
    ∑ n ∈ Finset.Icc a (b - 1), A n * (f n - f (n + 1))
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hemp : Finset.Icc a (a - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, add_zero, hdiff a ha]; ring
  | succ m hm ih =>
    have hins1 : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hins2 : Finset.Icc a m = insert m (Finset.Icc a (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins1, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel,
        hins2, Finset.sum_insert (by simp; omega), hdiff (m + 1) (by omega), Nat.add_sub_cancel]
    ring

private lemma tel_Icc_sub (f : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a (b - 1), (f n - f (n + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc a (a - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, sub_self]
  | succ m hm ih =>
    have hins : Finset.Icc a m = insert m (Finset.Icc a (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Nat.add_sub_cancel, hins, Finset.sum_insert (by simp; omega), ih]; ring

private lemma norm_abel_sum_le {c : ℕ → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hA : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, c k‖ ≤ M)
    {f : ℕ → ℝ} {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hf_nn : ∀ n ∈ Finset.Icc a b, 0 ≤ f n)
    (hf_anti : ∀ n ∈ Finset.Icc a (b - 1), f (n + 1) ≤ f n) :
    ‖∑ n ∈ Finset.Icc a b, c n * (f n : ℂ)‖ ≤ 2 * M * f a := by
  rw [abel_sum_Icc_complex c f ha hab]
  have hfb_nn : 0 ≤ f b := hf_nn b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
  have hfa_nn : 0 ≤ f a := hf_nn a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
  have h1 : ‖(∑ k ∈ Finset.Icc 1 b, c k) * (f b : ℂ)‖ ≤ M * f b := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfb_nn]
    exact mul_le_mul_of_nonneg_right (hA b) hfb_nn
  have h2 : ‖(∑ k ∈ Finset.Icc 1 (a - 1), c k) * (f a : ℂ)‖ ≤ M * f a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfa_nn]
    exact mul_le_mul_of_nonneg_right (hA (a - 1)) hfa_nn
  have h3 : ‖∑ n ∈ Finset.Icc a (b - 1),
        (∑ k ∈ Finset.Icc 1 n, c k) * ((f n - f (n + 1) : ℝ) : ℂ)‖ ≤ M * (f a - f b) := by
    calc ‖∑ n ∈ Finset.Icc a (b - 1),
            (∑ k ∈ Finset.Icc 1 n, c k) * ((f n - f (n + 1) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc a (b - 1),
            ‖(∑ k ∈ Finset.Icc 1 n, c k) * ((f n - f (n + 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc a (b - 1), M * (f n - f (n + 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hdn : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n hn)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdn]
          exact mul_le_mul_of_nonneg_right (hA n) hdn
      _ = M * ∑ n ∈ Finset.Icc a (b - 1), (f n - f (n + 1)) := (Finset.mul_sum ..).symm
      _ = M * (f a - f b) := by rw [tel_Icc_sub f ha hab]
  have htri : ∀ x y z : ℂ, ‖x - y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := fun x y z =>
    (norm_add_le (x - y) z).trans (add_le_add (norm_sub_le x y) le_rfl)
  linarith [htri ((∑ k ∈ Finset.Icc 1 b, c k) * (f b : ℂ))
                 ((∑ k ∈ Finset.Icc 1 (a - 1), c k) * (f a : ℂ))
                 (∑ n ∈ Finset.Icc a (b - 1),
                   (∑ k ∈ Finset.Icc 1 n, c k) * ((f n - f (n + 1) : ℝ) : ℂ))]

private lemma abs_abel_sum_le_of_zero {c f : ℕ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hA : ∀ n : ℕ, |∑ k ∈ Finset.Icc 1 n, c k| ≤ M)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hA0 : ∑ k ∈ Finset.Icc 1 (a - 1), c k = 0)
    (hf_nn : ∀ n ∈ Finset.Icc a b, 0 ≤ f n)
    (hf_anti : ∀ n ∈ Finset.Icc a (b - 1), f (n + 1) ≤ f n) :
    |∑ n ∈ Finset.Icc a b, c n * f n| ≤ M * f a := by
  rw [abel_sum_Icc_real c f ha hab, hA0, zero_mul, sub_zero]
  have hfb_nn : 0 ≤ f b := hf_nn b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
  have h1 : |(∑ k ∈ Finset.Icc 1 b, c k) * f b| ≤ M * f b := by
    rw [abs_mul, abs_of_nonneg hfb_nn]
    exact mul_le_mul_of_nonneg_right (hA b) hfb_nn
  have h3 : |∑ n ∈ Finset.Icc a (b - 1), (∑ k ∈ Finset.Icc 1 n, c k) * (f n - f (n + 1))| ≤
      M * (f a - f b) := by
    calc |∑ n ∈ Finset.Icc a (b - 1), (∑ k ∈ Finset.Icc 1 n, c k) * (f n - f (n + 1))|
        ≤ ∑ n ∈ Finset.Icc a (b - 1), |(∑ k ∈ Finset.Icc 1 n, c k) * (f n - f (n + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc a (b - 1), M * (f n - f (n + 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hdn : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n hn)
          rw [abs_mul, abs_of_nonneg hdn]
          exact mul_le_mul_of_nonneg_right (hA n) hdn
      _ = M * ∑ n ∈ Finset.Icc a (b - 1), (f n - f (n + 1)) := (Finset.mul_sum ..).symm
      _ = M * (f a - f b) := by rw [tel_Icc_sub f ha hab]
  linarith [abs_add_le ((∑ k ∈ Finset.Icc 1 b, c k) * f b)
                       (∑ n ∈ Finset.Icc a (b - 1), (∑ k ∈ Finset.Icc 1 n, c k) * (f n - f (n + 1)))]

/-! ### Elementary Non-Vanishing of Partial Sums of `L(1, χ_j)` mod `11` -/

private lemma sqrt_five_bounds : (2.23 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.24 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  exact ⟨by nlinarith, by nlinarith⟩

private lemma cos_pi_div_five : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
  set x : ℝ := Real.pi / 5
  set c : ℝ := Real.cos x
  have hx_pos : 0 < x := by positivity
  have hsin_eq : Real.sin (2 * x) = Real.sin (3 * x) := by
    have : Real.pi - 2 * x = 3 * x := by dsimp only [x]; ring
    rw [← this, Real.sin_pi_sub]
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by dsimp only [x]; linarith [Real.pi_pos])
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp only [x]; linarith [Real.pi_pos],
                             by dsimp only [x]; linarith [Real.pi_pos]⟩
  have h2 := Real.sin_two_mul x
  have h3 := Real.sin_three_mul x
  have hpyth := Real.sin_sq x
  have hpoly : 4 * c ^ 2 - 2 * c - 1 = 0 := by
    have hmul : Real.sin x * (4 * c ^ 2 - 2 * c - 1) = 0 := by
      dsimp only [c]
      nlinarith
    exact (mul_eq_zero.mp hmul).resolve_left hsin_pos.ne'
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : (c - (1 + Real.sqrt 5) / 4) * (c - (1 - Real.sqrt 5) / 4) = 0 := by
    nlinarith
  have hneg : c - (1 - Real.sqrt 5) / 4 ≠ 0 := by
    linarith [sqrt_five_bounds.1]
  linarith [(mul_eq_zero.mp hfac).resolve_right hneg]

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h := Real.cos_two_mul (Real.pi / 5)
  rw [show 2 * (Real.pi / 5) = 2 * Real.pi / 5 by ring, cos_pi_div_five] at h
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma cos_2pi_div_10 (k : ℕ) :
    Real.cos (2 * Real.pi * ((k % 10 : ℕ) : ℝ) / 10) =
    match k % 10 with
    | 0 => 1
    | 1 => (1 + Real.sqrt 5) / 4
    | 2 => (Real.sqrt 5 - 1) / 4
    | 3 => (1 - Real.sqrt 5) / 4
    | 4 => -(1 + Real.sqrt 5) / 4
    | 5 => -1
    | 6 => -(1 + Real.sqrt 5) / 4
    | 7 => (1 - Real.sqrt 5) / 4
    | 8 => (Real.sqrt 5 - 1) / 4
    | _ => (1 + Real.sqrt 5) / 4 := by
  have hm : k % 10 < 10 := Nat.mod_lt k (by norm_num)
  interval_cases h : k % 10
  · simp
  · rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 10 = Real.pi / 5 by push_cast; ring]
    exact cos_pi_div_five
  · rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 10 = 2 * Real.pi / 5 by push_cast; ring]
    exact cos_two_pi_div_five
  · rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / 10 = Real.pi - 2 * Real.pi / 5 by push_cast; ring,
        Real.cos_pi_sub, cos_two_pi_div_five]
    change -((Real.sqrt 5 - 1) / 4) = (1 - Real.sqrt 5) / 4; ring
  · rw [show 2 * Real.pi * ((4 : ℕ) : ℝ) / 10 = Real.pi - Real.pi / 5 by push_cast; ring,
        Real.cos_pi_sub, cos_pi_div_five]
    change -((1 + Real.sqrt 5) / 4) = -(1 + Real.sqrt 5) / 4; ring
  · rw [show 2 * Real.pi * ((5 : ℕ) : ℝ) / 10 = Real.pi by push_cast; ring, Real.cos_pi]; rfl
  · rw [show 2 * Real.pi * ((6 : ℕ) : ℝ) / 10 = 2 * Real.pi - (Real.pi - Real.pi / 5) by push_cast; ring,
        Real.cos_two_pi_sub, Real.cos_pi_sub, cos_pi_div_five]
    change -((1 + Real.sqrt 5) / 4) = -(1 + Real.sqrt 5) / 4; ring
  · rw [show 2 * Real.pi * ((7 : ℕ) : ℝ) / 10 = 2 * Real.pi - (Real.pi - 2 * Real.pi / 5) by push_cast; ring,
        Real.cos_two_pi_sub, Real.cos_pi_sub, cos_two_pi_div_five]
    change -((Real.sqrt 5 - 1) / 4) = (1 - Real.sqrt 5) / 4; ring
  · rw [show 2 * Real.pi * ((8 : ℕ) : ℝ) / 10 = 2 * Real.pi - 2 * Real.pi / 5 by push_cast; ring,
        Real.cos_two_pi_sub, cos_two_pi_div_five]; rfl
  · rw [show 2 * Real.pi * ((9 : ℕ) : ℝ) / 10 = 2 * Real.pi - Real.pi / 5 by push_cast; ring,
        Real.cos_two_pi_sub, cos_pi_div_five]; rfl

private lemma eReal_re (x : ℝ) : (eReal x).re = Real.cos (2 * Real.pi * x) := by
  unfold eReal
  rw [show (2 * ↑Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]

private def cos10r (k : ℕ) : ℝ :=
  match k % 10 with
  | 0 => 1
  | 1 => (1 + Real.sqrt 5) / 4
  | 2 => (Real.sqrt 5 - 1) / 4
  | 3 => (1 - Real.sqrt 5) / 4
  | 4 => -(1 + Real.sqrt 5) / 4
  | 5 => -1
  | 6 => -(1 + Real.sqrt 5) / 4
  | 7 => (1 - Real.sqrt 5) / 4
  | 8 => (Real.sqrt 5 - 1) / 4
  | _ => (1 + Real.sqrt 5) / 4

private lemma chi11_re_eq (j n : ℕ) :
    (chi11 j n).re = if n % 11 = 0 then 0 else cos10r (j * dlog11 n) := by
  unfold chi11
  split_ifs with h0
  · simp
  · rw [eReal_re]
    set m : ℕ := j * dlog11 n
    set q : ℕ := m / 10
    have hdm : 10 * q + m % 10 = m := Nat.div_add_mod m 10
    have harg : 2 * Real.pi * ((j : ℝ) * (dlog11 n : ℝ) / 10) =
        2 * Real.pi * ((m % 10 : ℕ) : ℝ) / 10 + (q : ℤ) * (2 * Real.pi) := by
      have hdm_r : (10 : ℝ) * (q : ℝ) + ((m % 10 : ℕ) : ℝ) = (j : ℝ) * (dlog11 n : ℝ) := by
        dsimp only [m]; exact_mod_cast hdm
      rw [Int.cast_natCast, ← hdm_r]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
    exact cos_2pi_div_10 m

private lemma chi11_re_symm {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) (n : ℕ) :
    (chi11 (10 - j) n).re = (chi11 j n).re := by
  rw [chi11_re_eq, chi11_re_eq]
  split_ifs with h0
  · rfl
  · have hcos : ∀ r : ℕ, cos10r ((10 - j) * r) = cos10r (j * r) := by
      intro r
      have hmod : (10 - j) * r % 10 = (10 - (j * r % 10)) % 10 := by
        have h1 : (10 - j) * r + j * r = 10 * r := by
          rw [← add_mul, Nat.sub_add_cancel (by omega : j ≤ 10)]
        omega
      unfold cos10r
      rw [hmod]
      have hr10 : j * r % 10 < 10 := Nat.mod_lt _ (by norm_num)
      interval_cases (j * r % 10) <;> norm_num
    exact hcos (dlog11 n)

private def cos10a (k : ℕ) : ℤ :=
  match k % 10 with
  | 0 => 4 | 1 => 1 | 2 => -1 | 3 => 1 | 4 => -1
  | 5 => -4 | 6 => -1 | 7 => 1 | 8 => -1 | _ => 1

private def cos10b (k : ℕ) : ℤ :=
  match k % 10 with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => -1
  | 5 => 0 | 6 => -1 | 7 => -1 | 8 => 1 | _ => 1

private lemma cos10r_eq_ab (k : ℕ) :
    cos10r k = ((cos10a k : ℝ) + (cos10b k : ℝ) * Real.sqrt 5) / 4 := by
  have hk : k % 10 < 10 := Nat.mod_lt k (by norm_num)
  unfold cos10r cos10a cos10b
  interval_cases h : k % 10
  · change (1 : ℝ) = (((4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) / 4; norm_num
  · change (1 + Real.sqrt 5) / 4 = (((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 5) / 4; push_cast; ring
  · change (Real.sqrt 5 - 1) / 4 = (((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 5) / 4; push_cast; ring
  · change (1 - Real.sqrt 5) / 4 = (((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt 5) / 4; push_cast; ring
  · change -(1 + Real.sqrt 5) / 4 = (((-1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt 5) / 4; push_cast; ring
  · change (-1 : ℝ) = (((-4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) / 4; norm_num
  · change -(1 + Real.sqrt 5) / 4 = (((-1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt 5) / 4; push_cast; ring
  · change (1 - Real.sqrt 5) / 4 = (((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt 5) / 4; push_cast; ring
  · change (Real.sqrt 5 - 1) / 4 = (((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 5) / 4; push_cast; ring
  · change (1 + Real.sqrt 5) / 4 = (((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 5) / 4; push_cast; ring

private lemma chi11_ab_bound_fin :
    ∀ j : Fin 5, ∀ K : Fin 11,
      let A : ℤ := ∑ r ∈ Finset.Icc 1 K.val,
        if r % 11 = 0 then 0 else cos10a ((j.val + 1) * dlog11 r)
      let B : ℤ := ∑ r ∈ Finset.Icc 1 K.val,
        if r % 11 = 0 then 0 else cos10b ((j.val + 1) * dlog11 r)
      |A * 100 + B * 223| ≤ 1200 ∧ |A * 100 + B * 224| ≤ 1200 := by
  decide

private lemma chi11_re_partial_le_3 {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) (N : ℕ) :
    |∑ k ∈ Finset.Icc 1 N, (chi11 j k).re| ≤ 3 := by
  have heq : ∑ k ∈ Finset.Icc 1 N, (chi11 j k).re =
      ∑ r ∈ Finset.Icc 1 (N % 11), (chi11 j r).re := by
    have := congrArg Complex.re (chi11_partial_sum_eq_mod hj1 hj9 N)
    simpa [Complex.re_sum] using this
  rw [heq]
  set K : ℕ := N % 11
  have hK : K < 11 := Nat.mod_lt N (by norm_num)
  obtain ⟨hs5_lo, hs5_hi⟩ := sqrt_five_bounds
  have hcore : ∀ j0 : ℕ, 1 ≤ j0 → j0 ≤ 5 →
      |∑ r ∈ Finset.Icc 1 K, (chi11 j0 r).re| ≤ 3 := by
    intro j0 hj01 hj05
    set A : ℤ := ∑ r ∈ Finset.Icc 1 K, if r % 11 = 0 then 0 else cos10a (j0 * dlog11 r)
    set B : ℤ := ∑ r ∈ Finset.Icc 1 K, if r % 11 = 0 then 0 else cos10b (j0 * dlog11 r)
    have hsum_eq : ∑ r ∈ Finset.Icc 1 K, (chi11 j0 r).re =
        ((A : ℝ) + (B : ℝ) * Real.sqrt 5) / 4 := by
      have h1 : ∀ r ∈ Finset.Icc 1 K, (chi11 j0 r).re =
          ((if r % 11 = 0 then (0 : ℤ) else cos10a (j0 * dlog11 r) : ℤ) : ℝ) / 4 +
          ((if r % 11 = 0 then (0 : ℤ) else cos10b (j0 * dlog11 r) : ℤ) : ℝ) * Real.sqrt 5 / 4 := by
        intro r _
        rw [chi11_re_eq]
        split_ifs
        · simp
        · rw [cos10r_eq_ab]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
          ← Finset.sum_mul]
      dsimp only [A, B]
      rw [Int.cast_sum, Int.cast_sum]; ring
    have hfin := chi11_ab_bound_fin ⟨j0 - 1, by omega⟩ ⟨K, hK⟩
    have hj0_eq : (j0 - 1) + 1 = j0 := by omega
    simp only [hj0_eq] at hfin
    rcases hfin with ⟨h223, h224⟩
    have h223_r : |(A : ℝ) * 100 + (B : ℝ) * 223| ≤ 1200 := by exact_mod_cast h223
    have h224_r : |(A : ℝ) * 100 + (B : ℝ) * 224| ≤ 1200 := by exact_mod_cast h224
    rw [hsum_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    rw [abs_le] at h223_r h224_r ⊢
    by_cases hB : 0 ≤ (B : ℝ)
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  by_cases h5 : j ≤ 5
  · exact hcore j hj1 h5
  · rw [show ∑ r ∈ Finset.Icc 1 K, (chi11 j r).re =
        ∑ r ∈ Finset.Icc 1 K, (chi11 (10 - j) r).re by
      refine Finset.sum_congr rfl fun r _ => ?_
      have := chi11_re_symm (j := 10 - j) (by omega) (by omega) r
      rwa [show 10 - (10 - j) = j by omega] at this]
    exact hcore (10 - j) (by omega) (by omega)

private lemma chi11_re_S11_ge_half {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) :
    (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 11, (chi11 j n).re * (1 / (n : ℝ)) := by
  obtain ⟨hs5_lo, hs5_hi⟩ := sqrt_five_bounds
  have hcore : ∀ j0 : ℕ, j0 ∈ ({1, 2, 3, 4, 5} : Finset ℕ) →
      (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 11, (chi11 j0 n).re * (1 / (n : ℝ)) := by
    intro j0 hj0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj0
    have h11 : Finset.Icc 1 11 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) := by decide
    rcases hj0 with rfl | rfl | rfl | rfl | rfl
    · rw [h11]; norm_num [Finset.sum_insert, Finset.sum_singleton, chi11_re_eq, dlog11, cos10r]; linarith
    · rw [h11]; norm_num [Finset.sum_insert, Finset.sum_singleton, chi11_re_eq, dlog11, cos10r]; linarith
    · rw [h11]; norm_num [Finset.sum_insert, Finset.sum_singleton, chi11_re_eq, dlog11, cos10r]; linarith
    · rw [h11]; norm_num [Finset.sum_insert, Finset.sum_singleton, chi11_re_eq, dlog11, cos10r]; linarith
    · rw [h11]; norm_num [Finset.sum_insert, Finset.sum_singleton, chi11_re_eq, dlog11, cos10r]
  by_cases h5 : j ≤ 5
  · exact hcore j (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  · rw [show ∑ n ∈ Finset.Icc 1 11, (chi11 j n).re * (1 / (n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 11, (chi11 (10 - j) n).re * (1 / (n : ℝ)) by
      refine Finset.sum_congr rfl fun n _ => ?_
      have := chi11_re_symm (j := 10 - j) (by omega) (by omega) n
      rw [show 10 - (10 - j) = j by omega] at this
      rw [this]]
    exact hcore (10 - j) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

private lemma chi11_L_partial_norm_ge_quarter {j N : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) (hN : 11 ≤ N) :
    (1 / 4 : ℝ) ≤ ‖∑ m ∈ Finset.Icc 1 N, chi11 j m / (m : ℂ)‖ := by
  suffices hre : (1 / 4 : ℝ) ≤ (∑ m ∈ Finset.Icc 1 N, chi11 j m / (m : ℂ)).re by
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hre_eq : (∑ m ∈ Finset.Icc 1 N, chi11 j m / (m : ℂ)).re =
      ∑ m ∈ Finset.Icc 1 N, (chi11 j m).re * (1 / (m : ℝ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [div_eq_mul_inv, show (m : ℂ)⁻¹ = ((1 / (m : ℝ) : ℝ) : ℂ) by push_cast; simp,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre_eq]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 11 ∪ Finset.Icc 12 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 11) (Finset.Icc 12 N) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead := chi11_re_S11_ge_half hj1 hj9
  by_cases h12 : 12 ≤ N
  · have hA11 : ∑ k ∈ Finset.Icc 1 11, (chi11 j k).re = 0 := by
      have := congrArg Complex.re (chi11_partial_sum_eq_mod hj1 hj9 11)
      simpa [Complex.re_sum] using this
    have htail := abs_abel_sum_le_of_zero (c := fun k => (chi11 j k).re) (f := fun m => 1 / (m : ℝ))
      (M := 3) (by norm_num) (chi11_re_partial_le_3 hj1 hj9)
      (a := 12) (b := N) (by norm_num) h12 hA11
      (fun m _ => by positivity)
      (fun m hm => one_div_le_one_div_of_le
        (by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : 0 < m))
        (by exact_mod_cast Nat.le_succ m))
    have htail_val : (3 : ℝ) * (1 / ((12 : ℕ) : ℝ)) = 1 / 4 := by norm_num
    rw [htail_val] at htail
    linarith [(abs_le.mp htail).1]
  · have hemp : Finset.Icc 12 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    linarith

/-! ### Uniform Bound on `∑_{p ≤ x} (log p) χ_j(p) / p` -/

private lemma mult_eq_card_dvd {p n x : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n) (hnx : n ≤ x) :
    (multiplicity p n : ℝ) =
    ∑ k ∈ Finset.Icc 1 x, if p ^ k ∣ n then (1 : ℝ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hiff : ∀ k : ℕ, p ^ k ∣ n ↔ k ≤ multiplicity p n := by
    intro k
    rw [pow_dvd_iff_le_emultiplicity, ← multiplicity_eq_emultiplicity (by omega : n ≠ 0)]
    exact_mod_cast Iff.rfl
  have hmult_le : multiplicity p n ≤ x := by
    have hd : p ^ multiplicity p n ∣ n := (hiff _).mpr le_rfl
    have hle1 : p ^ multiplicity p n ≤ n := Nat.le_of_dvd (by omega) hd
    have hle2 : multiplicity p n < p ^ multiplicity p n := Nat.lt_pow_self hp.one_lt
    omega
  have hfilt : (Finset.Icc 1 x).filter (fun k => p ^ k ∣ n) = Finset.Icc 1 (multiplicity p n) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, hiff]; omega
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      hfilt, Nat.card_Icc]
  have : multiplicity p n + 1 - 1 = multiplicity p n := by omega
  rw [this]

private lemma hyperbola_chi11 (j x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, ((Real.log (n : ℝ) : ℝ) : ℂ) * chi11 j n / (n : ℂ) =
    ∑ p ∈ (Finset.Iic x).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 x,
      ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j (p ^ k) / ((p ^ k : ℕ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 (x / p ^ k), chi11 j m / (m : ℂ) := by
  have hexpand : ∀ n ∈ Finset.Icc 1 x,
      ((Real.log (n : ℝ) : ℝ) : ℂ) * chi11 j n / (n : ℂ) =
      ∑ p ∈ (Finset.Iic x).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 x,
        if p ^ k ∣ n then ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j n / (n : ℂ) else 0 := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
    rw [log_eq_sum_multiplicity (by omega) hnx]
    rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [mult_eq_card_dvd hp_prime hn1 hnx, Complex.ofReal_mul, Complex.ofReal_sum,
        Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpk_pos : 0 < p ^ k := pow_pos hp_prime.pos k
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => n / p ^ k) ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hmem, hd⟩
    rcases Finset.mem_Icc.mp hmem with ⟨hn1, hnx⟩
    refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnx⟩
    have := Nat.div_mul_cancel hd
    by_contra h0; push Not at h0
    have hz : n / p ^ k = 0 := Nat.lt_one_iff.mp h0
    rw [hz, zero_mul] at this; omega
  · intro n1 hn1 n2 hn2 heq
    have h1 := Nat.div_mul_cancel (Finset.mem_filter.mp hn1).2
    have h2 := Nat.div_mul_cancel (Finset.mem_filter.mp hn2).2
    rw [← h1, ← h2, heq]
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmx⟩
    refine ⟨p ^ k * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right _ _⟩,
            Nat.mul_div_cancel_left m hpk_pos⟩
    calc p ^ k * m ≤ p ^ k * (x / p ^ k) := Nat.mul_le_mul_left _ hmx
      _ ≤ x := Nat.mul_div_le x (p ^ k)
  · intro n hn
    have hd : p ^ k ∣ n := (Finset.mem_filter.mp hn).2
    have hmul : p ^ k * (n / p ^ k) = n := Nat.mul_div_cancel' hd
    have hchi : chi11 j n = chi11 j (p ^ k) * chi11 j (n / p ^ k) := by
      conv_lhs => rw [← hmul]; exact chi11_mul j (p ^ k) (n / p ^ k)
    have hnc : (n : ℂ) = ((p ^ k : ℕ) : ℂ) * ((n / p ^ k : ℕ) : ℂ) := by
      exact_mod_cast hmul.symm
    rw [hchi, hnc]; ring

private lemma mertensS_chi11_norm_le {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) (x : ℕ) :
    ‖∑ p ∈ (Finset.Iic x).filter Nat.Prime,
      ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)‖ ≤ 860 := by
  by_cases hx11 : x < 11
  · calc ‖∑ p ∈ (Finset.Iic x).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)‖
        ≤ ∑ p ∈ (Finset.Iic x).filter Nat.Prime,
            ‖((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ (Finset.Iic x).filter Nat.Prime, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by
            exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
          have hlog_le : Real.log (p : ℝ) ≤ (p : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos hp_pos]
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
              Complex.norm_natCast]
          calc Real.log (p : ℝ) * ‖chi11 j p‖ / (p : ℝ)
              ≤ Real.log (p : ℝ) * 1 / (p : ℝ) := by gcongr; exact norm_chi11_le j p
            _ = Real.log (p : ℝ) / (p : ℝ) := by ring
            _ ≤ 1 := (div_le_one hp_pos).mpr hlog_le
      _ = (((Finset.Iic x).filter Nat.Prime).card : ℝ) := by simp
      _ ≤ ((Finset.Iic x).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = (x + 1 : ℝ) := by rw [Nat.card_Iic]; push_cast; ring
      _ ≤ 860 := by exact_mod_cast (show x + 1 ≤ 860 by omega)
  · have hx_ge : 11 ≤ x := by omega
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    set S_chi : ℂ := ∑ p ∈ (Finset.Iic x).filter Nat.Prime,
      ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)
    set L_x : ℂ := ∑ m ∈ Finset.Icc 1 x, chi11 j m / (m : ℂ)
    set LHS : ℂ := ∑ n ∈ Finset.Icc 1 x, ((Real.log (n : ℝ) : ℝ) : ℂ) * chi11 j n / (n : ℂ)
    set E_tail : ℂ := ∑ p ∈ (Finset.Iic x).filter Nat.Prime,
      ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ) *
        ∑ m ∈ Finset.Icc (x / p + 1) x, chi11 j m / (m : ℂ)
    set E_pow : ℂ := ∑ p ∈ (Finset.Iic x).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 x,
      ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j (p ^ k) / ((p ^ k : ℕ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 (x / p ^ k), chi11 j m / (m : ℂ)
    -- Relate S_chi * L_x to LHS + E_tail - E_pow
    have hrel : S_chi * L_x = LHS + E_tail - E_pow := by
      have hhyp := hyperbola_chi11 j x
      have hk_split : ∀ p ∈ (Finset.Iic x).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 1 x,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j (p ^ k) / ((p ^ k : ℕ) : ℂ) *
              ∑ m ∈ Finset.Icc 1 (x / p ^ k), chi11 j m / (m : ℂ) =
          ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ) * L_x -
          ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ) *
            ∑ m ∈ Finset.Icc (x / p + 1) x, chi11 j m / (m : ℂ) +
          ∑ k ∈ Finset.Icc 2 x,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j (p ^ k) / ((p ^ k : ℕ) : ℂ) *
              ∑ m ∈ Finset.Icc 1 (x / p ^ k), chi11 j m / (m : ℂ) := by
        intro p hp
        have hIcc : Finset.Icc 1 x = insert 1 (Finset.Icc 2 x) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [pow_one]
        have hm_split : Finset.Icc 1 x = Finset.Icc 1 (x / p) ∪ Finset.Icc (x / p + 1) x := by
          have hle : x / p ≤ x := Nat.div_le_self x p
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]
          constructor
          · rintro ⟨h1, h2⟩
            rcases le_or_gt m (x / p) with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hle⟩
            · exact ⟨Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h1), h2⟩
        have hm_disj : Disjoint (Finset.Icc 1 (x / p)) (Finset.Icc (x / p + 1) x) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_Icc] at h1 h2
          exact Nat.not_lt_of_ge h1.2 (Nat.lt_of_succ_le h2.1)
        have hL_split : L_x = (∑ m ∈ Finset.Icc 1 (x / p), chi11 j m / (m : ℂ)) +
            ∑ m ∈ Finset.Icc (x / p + 1) x, chi11 j m / (m : ℂ) := by
          dsimp only [L_x]; rw [hm_split, Finset.sum_union hm_disj]
        rw [hL_split]; ring
      have hLHS_eq : LHS = S_chi * L_x - E_tail + E_pow := by
        change LHS = _
        dsimp only [LHS]
        rw [hhyp, Finset.sum_congr rfl hk_split, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul]
      rw [hLHS_eq]; ring
    -- Bound ‖LHS‖ ≤ 25
    have hLHS_le : ‖LHS‖ ≤ 25 := by
      have hsplit : Finset.Icc 1 x = insert 1 (insert 2 (Finset.Icc 3 x)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1_not : 1 ∉ insert 2 (Finset.Icc 3 x) := by simp
      have h2_not : 2 ∉ Finset.Icc 3 x := by simp
      have htail_le : ‖∑ n ∈ Finset.Icc 3 x,
          ((Real.log (n : ℝ) : ℝ) : ℂ) * chi11 j n / (n : ℂ)‖ ≤ 20 := by
        have hrew : ∑ n ∈ Finset.Icc 3 x,
            ((Real.log (n : ℝ) : ℝ) : ℂ) * chi11 j n / (n : ℂ) =
            ∑ n ∈ Finset.Icc 3 x, chi11 j n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun n _ => by push_cast; ring
        rw [hrew]
        have h1_lt_log3 : 1 < Real.log (3 : ℝ) := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          linarith [Real.exp_one_lt_d9]
        have hab := norm_abel_sum_le (c := chi11 j) (M := 10) (by norm_num)
          (chi11_partial_sum_le hj1 hj9) (f := fun n => Real.log (n : ℝ) / (n : ℝ))
          (a := 3) (b := x) (by norm_num) (by omega)
          (fun n hn => div_nonneg (Real.log_nonneg (by exact_mod_cast (by
            have := (Finset.mem_Icc.mp hn).1; omega : 1 ≤ n))) (by positivity))
          (fun n hn => by
            have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hlog_ge : 1 ≤ Real.log (n : ℝ) :=
              h1_lt_log3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
            have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
              have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
              rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hl
              have hs : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
                push_cast; field_simp; ring
              linarith
            rw [div_le_div_iff₀ hn1_pos hn_pos]
            have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
              have := mul_le_mul_of_nonneg_left hstep hn_pos.le
              have hc : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
              linarith
            rw [Nat.cast_add, Nat.cast_one] at hmul ⊢
            nlinarith)
        have hlog3_le : Real.log (3 : ℝ) ≤ 2 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      have hterm2 : ‖((Real.log (2 : ℝ) : ℝ) : ℂ) * chi11 j 2 / (2 : ℂ)‖ ≤ 1 := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.log_nonneg (by norm_num)), Complex.norm_ofNat]
        have hlog2 := Real.log_two_lt_d9
        have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
        have hchi := norm_chi11_le j 2
        nlinarith
      dsimp only [LHS]
      rw [hsplit, Finset.sum_insert h1_not, Finset.sum_insert h2_not]
      simp only [Nat.cast_one, Real.log_one, Complex.ofReal_zero, zero_mul, zero_div, zero_add]
      have htri := norm_add_le (((Real.log (2 : ℝ) : ℝ) : ℂ) * chi11 j 2 / (2 : ℂ))
        (∑ n ∈ Finset.Icc 3 x, ((Real.log (n : ℝ) : ℝ) : ℂ) * chi11 j n / (n : ℂ))
      linarith
    -- Bound ‖E_tail‖ ≤ 30
    have hE_tail_le : ‖E_tail‖ ≤ 30 := by
      have hterm : ∀ p ∈ (Finset.Iic x).filter Nat.Prime,
          ‖((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ) *
            ∑ m ∈ Finset.Icc (x / p + 1) x, chi11 j m / (m : ℂ)‖ ≤
          (20 / (x : ℝ)) * Real.log (p : ℝ) := by
        intro p hp
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_le : p ≤ x := Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.pos)
        have htail_norm : ‖∑ m ∈ Finset.Icc (x / p + 1) x, chi11 j m / (m : ℂ)‖ ≤
            20 * (p : ℝ) / (x : ℝ) := by
          by_cases hle : x / p + 1 ≤ x
          · have hrew : ∑ m ∈ Finset.Icc (x / p + 1) x, chi11 j m / (m : ℂ) =
                ∑ m ∈ Finset.Icc (x / p + 1) x, chi11 j m * ((1 / (m : ℝ) : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun m _ => by push_cast; simp [div_eq_mul_inv]
            rw [hrew]
            have hab := norm_abel_sum_le (c := chi11 j) (M := 10) (by norm_num)
              (chi11_partial_sum_le hj1 hj9) (f := fun m => 1 / (m : ℝ))
              (a := x / p + 1) (b := x) (Nat.succ_pos _) hle
              (fun m _ => by positivity)
              (fun m hm => one_div_le_one_div_of_le
                (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.succ_pos (x / p)) (Finset.mem_Icc.mp hm).1)
                (by exact_mod_cast Nat.le_succ m))
            have hq_gt : (x : ℝ) < (p : ℝ) * ((x / p + 1 : ℕ) : ℝ) := by
              have hdm := Nat.div_add_mod x p
              have hlt := Nat.mod_lt x hp_prime.pos
              exact_mod_cast (show x < p * (x / p + 1) by nlinarith)
            have hinv : 1 / ((x / p + 1 : ℕ) : ℝ) ≤ (p : ℝ) / (x : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hx_pos]; linarith
            calc ‖∑ m ∈ Finset.Icc (x / p + 1) x, chi11 j m * ((1 / (m : ℝ) : ℝ) : ℂ)‖
                ≤ 2 * 10 * (1 / ((x / p + 1 : ℕ) : ℝ)) := hab
              _ ≤ 2 * 10 * ((p : ℝ) / (x : ℝ)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
              _ = 20 * (p : ℝ) / (x : ℝ) := by ring
          · have hemp : Finset.Icc (x / p + 1) x = ∅ := Finset.Icc_eq_empty hle
            rw [hemp, Finset.sum_empty, norm_zero]; positivity
        rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hlog_nn, Complex.norm_natCast]
        calc Real.log (p : ℝ) * ‖chi11 j p‖ / (p : ℝ) *
                ‖∑ m ∈ Finset.Icc (x / p + 1) x, chi11 j m / (m : ℂ)‖
            ≤ Real.log (p : ℝ) * 1 / (p : ℝ) * (20 * (p : ℝ) / (x : ℝ)) := by
              gcongr; exact norm_chi11_le j p
          _ = (20 / (x : ℝ)) * Real.log (p : ℝ) := by field_simp [hp_pos.ne', hx_pos.ne']
      calc ‖E_tail‖
          ≤ ∑ p ∈ (Finset.Iic x).filter Nat.Prime,
              ‖((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ) *
                ∑ m ∈ Finset.Icc (x / p + 1) x, chi11 j m / (m : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ (Finset.Iic x).filter Nat.Prime, (20 / (x : ℝ)) * Real.log (p : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (20 / (x : ℝ)) * ∑ p ∈ (Finset.Iic x).filter Nat.Prime, Real.log (p : ℝ) :=
            (Finset.mul_sum ..).symm
        _ = (20 / (x : ℝ)) * Chebyshev.theta (x : ℝ) := by
            congr 1; rw [Chebyshev.theta_eq_sum_Icc]
            have heq_set : (Finset.Iic x).filter Nat.Prime =
                (Finset.Icc 0 ⌊(x : ℝ)⌋₊).filter Nat.Prime := by
              ext p; simp [Nat.floor_natCast]
            rw [heq_set]
        _ ≤ (20 / (x : ℝ)) * (Real.log 4 * (x : ℝ)) :=
            mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx_pos.le) (by positivity)
        _ = 20 * Real.log 4 := by field_simp [hx_pos.ne']
        _ ≤ 30 := by
            have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            linarith [Real.log_two_lt_d9]
    -- Bound ‖E_pow‖ ≤ 160
    have hE_pow_le : ‖E_pow‖ ≤ 160 := by
      have hL_le20 : ∀ M : ℕ, ‖∑ m ∈ Finset.Icc 1 M, chi11 j m / (m : ℂ)‖ ≤ 20 := by
        intro M
        by_cases hM1 : 1 ≤ M
        · have hrew : ∑ m ∈ Finset.Icc 1 M, chi11 j m / (m : ℂ) =
              ∑ m ∈ Finset.Icc 1 M, chi11 j m * ((1 / (m : ℝ) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun m _ => by push_cast; simp [div_eq_mul_inv]
          rw [hrew]
          have hab := norm_abel_sum_le (c := chi11 j) (M := 10) (by norm_num)
            (chi11_partial_sum_le hj1 hj9) (f := fun m => 1 / (m : ℝ))
            (a := 1) (b := M) le_rfl hM1
            (fun m _ => by positivity)
            (fun m hm => one_div_le_one_div_of_le
              (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
              (by exact_mod_cast Nat.le_succ m))
          have h1 : (2 : ℝ) * 10 * (1 / ((1 : ℕ) : ℝ)) = 20 := by norm_num
          linarith
        · have hemp : Finset.Icc 1 M = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty, norm_zero]; norm_num
      have hgeo : ∀ p : ℕ, p.Prime →
          ∑ k ∈ Finset.Icc 2 x, (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        set r : ℝ := 1 / (p : ℝ)
        have hr_pos : 0 < r := by positivity
        have hr_lt : r < 1 := by dsimp only [r]; rw [div_lt_one (by linarith)]; linarith
        have hrew : ∑ k ∈ Finset.Icc 2 x, (1 : ℝ) / (p : ℝ) ^ k =
            r ^ 2 * ∑ i ∈ Finset.range (x - 1), r ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
          · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega)
          · intro k1 hk1 k2 hk2 heq
            rcases Finset.mem_Icc.mp hk1 with ⟨_, _⟩
            rcases Finset.mem_Icc.mp hk2 with ⟨_, _⟩; omega
          · intro i hi; have := Finset.mem_range.mp hi
            exact ⟨i + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk2, _⟩
            rw [show (1 : ℝ) / (p : ℝ) ^ k = r ^ k by dsimp only [r]; rw [one_div_pow],
                ← pow_add, show 2 + (k - 2) = k by omega]
        rw [hrew, geom_sum_eq hr_lt.ne]
        have hfrac : (r ^ (x - 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
          rw [show (r ^ (x - 1) - 1) / (r - 1) = (1 - r ^ (x - 1)) / (1 - r) by
            have h1 : r - 1 ≠ 0 := by linarith
            have h2 : 1 - r ≠ 0 := by linarith
            field_simp; ring]
          gcongr; exact sub_le_self 1 (pow_nonneg hr_pos.le _)
        calc r ^ 2 * ((r ^ (x - 1) - 1) / (r - 1))
            ≤ r ^ 2 * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              dsimp only [r]
              have hp0 : (p : ℝ) ≠ 0 := by linarith
              have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp
      calc ‖E_pow‖
          ≤ ∑ p ∈ (Finset.Iic x).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 x,
              ‖((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j (p ^ k) / ((p ^ k : ℕ) : ℂ) *
                ∑ m ∈ Finset.Icc 1 (x / p ^ k), chi11 j m / (m : ℂ)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ p ∈ (Finset.Iic x).filter Nat.Prime,
              20 * Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 x, (1 : ℝ) / (p : ℝ) ^ k := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ => ?_
            have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by
              exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
            rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hlog_nn, Complex.norm_natCast, Nat.cast_pow]
            calc Real.log (p : ℝ) * ‖chi11 j (p ^ k)‖ / (p : ℝ) ^ k *
                    ‖∑ m ∈ Finset.Icc 1 (x / p ^ k), chi11 j m / (m : ℂ)‖
                ≤ Real.log (p : ℝ) * 1 / (p : ℝ) ^ k * 20 := by
                  gcongr
                  · exact norm_chi11_le j (p ^ k)
                  · exact hL_le20 (x / p ^ k)
              _ = 20 * Real.log (p : ℝ) * (1 / (p : ℝ) ^ k) := by ring
        _ ≤ ∑ p ∈ (Finset.Iic x).filter Nat.Prime,
              20 * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by
              exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
            have hg := mul_le_mul_of_nonneg_left (hgeo p (Finset.mem_filter.mp hp).2)
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hlog_nn)
            linarith [show 20 * Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) =
              20 * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) by ring]
        _ = 20 * ∑ p ∈ (Finset.Iic x).filter Nat.Prime,
              Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := (Finset.mul_sum ..).symm
        _ ≤ 20 * ∑ k ∈ Finset.Icc 2 x, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro p hp
              rw [Finset.mem_filter, Finset.mem_Iic] at hp
              exact Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
            · intro k hk _
              have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
        _ ≤ 20 * 8 := mul_le_mul_of_nonneg_left (sum_log_div_sq_le_eight x) (by norm_num)
        _ = 160 := by norm_num
    have hprod_le : ‖S_chi‖ * ‖L_x‖ ≤ 215 := by
      have htri : ∀ u v w : ℂ, ‖u + v - w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := fun u v w =>
        (norm_sub_le (u + v) w).trans (add_le_add (norm_add_le u v) le_rfl)
      have h1 : ‖S_chi‖ * ‖L_x‖ = ‖LHS + E_tail - E_pow‖ := by
        rw [← norm_mul, hrel]
      linarith [htri LHS E_tail E_pow]
    have hL_ge := chi11_L_partial_norm_ge_quarter hj1 hj9 hx_ge
    nlinarith [norm_nonneg S_chi]

/-! ### Mertens' First and Second Theorems in Arithmetic Progressions mod `11` -/

private def mertensS_ap (a n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Iic n).filter (fun p => p.Prime ∧ p % 11 = a), Real.log (p : ℝ) / (p : ℝ)

private lemma mertens_first_ap {a n : ℕ} (ha1 : 1 ≤ a) (ha10 : a ≤ 10) (hn : 1 ≤ n) :
    |mertensS_ap a n - (1 / 10 : ℝ) * Real.log (n : ℝ)| ≤ 800 := by
  have horth : (10 : ℝ) * mertensS_ap a n =
      (mertensS n - if 11 ≤ n then Real.log 11 / 11 else 0) +
      ∑ j ∈ Finset.Icc 1 9,
        (star (chi11 j a) * ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
          ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)).re := by
    have hsum_c : ((10 : ℝ) * mertensS_ap a n : ℝ) =
        (∑ j ∈ Finset.range 10,
          star (chi11 j a) * ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)).re := by
      have hswap : ∑ j ∈ Finset.range 10,
            star (chi11 j a) * ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
              ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ) =
          ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.range 10, star (chi11 j a) * chi11 j p := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hswap]
      simp_rw [chi11_orthog ha1 ha10]
      rw [Complex.re_sum]
      unfold mertensS_ap
      rw [Finset.mul_sum, ← Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      · simp
    rw [hsum_c]
    have hsplit : Finset.range 10 = insert 0 (Finset.Icc 1 9) := by decide
    rw [hsplit, Finset.sum_insert (by decide), Complex.add_re]
    congr 1
    · have h0 : (star (chi11 0 a) * ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 0 p / (p : ℂ)).re =
          ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
            if p % 11 = 0 then (0 : ℝ) else Real.log (p : ℝ) / (p : ℝ) := by
        have ha0 : a % 11 ≠ 0 := by omega
        simp only [chi11_principal, ha0, ↓reduceIte, star_one, one_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs
        · simp
        · rw [mul_one, div_eq_mul_inv, show (p : ℂ)⁻¹ = ((1 / (p : ℝ) : ℝ) : ℂ) by push_cast; simp,
              ← Complex.ofReal_mul, Complex.ofReal_re, mul_one_div]
      rw [h0]
      have h11 : ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
          (if p % 11 = 0 then Real.log (p : ℝ) / (p : ℝ) else 0) =
          if 11 ≤ n then Real.log 11 / 11 else 0 := by
        have hfilt : ((Finset.Iic n).filter Nat.Prime).filter (fun p => p % 11 = 0) =
            if 11 ≤ n then {11} else ∅ := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Iic]
          split_ifs with hn11
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hp⟩, hmod⟩
              have hd : 11 ∣ p := Nat.dvd_of_mod_eq_zero hmod
              exact ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp hd).symm
            · rintro rfl; exact ⟨⟨hn11, by decide⟩, by norm_num⟩
          · simp only [Finset.notMem_empty, iff_false]
            rintro ⟨⟨hpn, hp⟩, hmod⟩
            have hd : 11 ∣ p := Nat.dvd_of_mod_eq_zero hmod
            have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp hd
            omega
        rw [← Finset.sum_filter, hfilt]
        split_ifs <;> simp
      have hadd : (∑ p ∈ (Finset.Iic n).filter Nat.Prime,
            if p % 11 = 0 then (0 : ℝ) else Real.log (p : ℝ) / (p : ℝ)) +
          (∑ p ∈ (Finset.Iic n).filter Nat.Prime,
            if p % 11 = 0 then Real.log (p : ℝ) / (p : ℝ) else 0) = mertensS n := by
        rw [← Finset.sum_add_distrib]
        unfold mertensS
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      linarith
  have hm := mertens_first hn
  have h11_le : |(if 11 ≤ n then Real.log (11 : ℝ) / 11 else 0)| ≤ 1 := by
    split_ifs
    · rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]
      rw [div_le_one (by norm_num)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11)]
    · simp
  have hchar_le : |∑ j ∈ Finset.Icc 1 9,
        (star (chi11 j a) * ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
          ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)).re| ≤ 9 * 860 := by
    calc |∑ j ∈ Finset.Icc 1 9,
            (star (chi11 j a) * ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
              ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)).re|
        ≤ ∑ j ∈ Finset.Icc 1 9,
            |(star (chi11 j a) * ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
              ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 9, (860 : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hj9⟩
          calc _ ≤ ‖star (chi11 j a) * ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
                    ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)‖ :=
                  Complex.abs_re_le_norm _
            _ = ‖chi11 j a‖ * ‖∑ p ∈ (Finset.Iic n).filter Nat.Prime,
                    ((Real.log (p : ℝ) : ℝ) : ℂ) * chi11 j p / (p : ℂ)‖ := by
                  rw [norm_mul, norm_star]
            _ ≤ 1 * 860 := mul_le_mul (norm_chi11_le j a) (mertensS_chi11_norm_le hj1 hj9 n)
                  (norm_nonneg _) (by norm_num)
            _ = 860 := by norm_num
      _ = 9 * 860 := by simp [Nat.card_Icc]
  rw [abs_le] at hm h11_le hchar_le ⊢
  constructor <;> linarith

private theorem mertens_ap_interval_bound {a A B : ℕ} (ha1 : 1 ≤ a) (ha10 : a ≤ 10)
    (hA : 2 ≤ A) (hAB : A < B) :
    ∑ p ∈ (Finset.Ioc A B).filter (fun p => p.Prime ∧ p % 11 = a), (1 / (p : ℝ)) ≤
    (1 / 10 : ℝ) * Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + 2400 / Real.log (A : ℝ) := by
  let f : ℕ → ℝ := fun k => 1 / Real.log (k : ℝ)
  have hlogA_pos : 0 < Real.log (A : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlog_pos : ∀ k : ℕ, A ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hstep : ∀ k ∈ Finset.Ioc A B,
      (mertensS_ap a k - mertensS_ap a (k - 1)) * f k =
      if k.Prime ∧ k % 11 = a then 1 / (k : ℝ) else 0 := by
    intro k hk
    have hk_gt : A < k := (Finset.mem_Ioc.mp hk).1
    have hdiff : mertensS_ap a k - mertensS_ap a (k - 1) =
        if k.Prime ∧ k % 11 = a then Real.log (k : ℝ) / (k : ℝ) else 0 := by
      unfold mertensS_ap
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
  have hlhs : ∑ p ∈ (Finset.Ioc A B).filter (fun p => p.Prime ∧ p % 11 = a), (1 / (p : ℝ)) =
      ∑ k ∈ Finset.Ioc A B, (mertensS_ap a k - mertensS_ap a (k - 1)) * f k := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k hk => (hstep k hk).symm
  rw [hlhs, abel_sum_Ioc (mertensS_ap a) f hAB]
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
      ∑ k ∈ Finset.Ioc A (B - 1), mertensS_ap a k * (f k - f (k + 1)) ≤
      (1 / 10 : ℝ) * (Real.log (Real.log (B : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ))) +
      800 * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) := by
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
        rw [hIoc, Finset.sum_insert (by simp; omega), ih]; ring
    have htel_inv : ∀ m : ℕ, A + 1 ≤ m →
        ∑ k ∈ Finset.Ioc A (m - 1), (f k - f (k + 1)) = f (A + 1) - f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have hIoc : Finset.Ioc A j = insert j (Finset.Ioc A (j - 1)) := by
          have hj1 : 1 ≤ j := by omega
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        simp only [Nat.add_sub_cancel]
        rw [hIoc, Finset.sum_insert (by simp; omega), ih]; ring
    have hbound : ∑ k ∈ Finset.Ioc A (B - 1), mertensS_ap a k * (f k - f (k + 1)) ≤
        ∑ k ∈ Finset.Ioc A (B - 1),
          ((1 / 10 : ℝ) * (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
           800 * (f k - f (k + 1))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkA : A ≤ k := le_of_lt (Finset.mem_Ioc.mp hk).1
      have hfd_nn : 0 ≤ f k - f (k + 1) := by
        simp only [f]
        have h1 : 0 < Real.log (k : ℝ) := hlog_pos k hkA
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
        exact sub_nonneg.mpr (by gcongr)
      have hSk : mertensS_ap a k ≤ (1 / 10 : ℝ) * Real.log (k : ℝ) + 800 := by
        have := (abs_le.mp (mertens_first_ap ha1 ha10 (by omega : 1 ≤ k))).2
        linarith
      have hmul := mul_le_mul_of_nonneg_right hSk hfd_nn
      have hs := hlog_step k hkA
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl] at hs
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        htel_ll B (by omega), htel_inv B (by omega)] at hbound
    exact hbound
  have hB_hi : mertensS_ap a B * f B ≤ (1 / 10 : ℝ) + 800 / Real.log (B : ℝ) := by
    have hSB : mertensS_ap a B ≤ (1 / 10 : ℝ) * Real.log (B : ℝ) + 800 := by
      have := (abs_le.mp (mertens_first_ap ha1 ha10 (by omega : 1 ≤ B))).2; linarith
    have hfB_nn : 0 ≤ f B := div_nonneg (by norm_num) (hlog_pos B (by omega)).le
    have hmul := mul_le_mul_of_nonneg_right hSB hfB_nn
    have hrew : ((1 / 10 : ℝ) * Real.log (B : ℝ) + 800) * f B =
        (1 / 10 : ℝ) + 800 / Real.log (B : ℝ) := by
      simp only [f]; field_simp [(hlog_pos B (by omega)).ne']
    linarith
  have hA_lo : (1 / 10 : ℝ) * (Real.log (A : ℝ) / Real.log ((A + 1 : ℕ) : ℝ)) -
      800 / Real.log ((A + 1 : ℕ) : ℝ) ≤ mertensS_ap a A * f (A + 1) := by
    have hSA : (1 / 10 : ℝ) * Real.log (A : ℝ) - 800 ≤ mertensS_ap a A := by
      have := (abs_le.mp (mertens_first_ap ha1 ha10 (by omega : 1 ≤ A))).1; linarith
    have hfA_nn : 0 ≤ f (A + 1) := div_nonneg (by norm_num) (hlog_pos (A + 1) (by omega)).le
    have hmul := mul_le_mul_of_nonneg_right hSA hfA_nn
    have hrew : ((1 / 10 : ℝ) * Real.log (A : ℝ) - 800) * f (A + 1) =
        (1 / 10 : ℝ) * (Real.log (A : ℝ) / Real.log ((A + 1 : ℕ) : ℝ)) -
        800 / Real.log ((A + 1 : ℕ) : ℝ) := by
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
  have herr_A1 : 800 / Real.log ((A + 1 : ℕ) : ℝ) ≤ 800 / Real.log (A : ℝ) := by gcongr
  have herr_B : 800 / Real.log (B : ℝ) ≤ 800 / Real.log (A : ℝ) := by
    have : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hAB.le)
    gcongr
  have hlog_div : Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) =
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) :=
    (Real.log_div hlogB_pos.ne' hlogA_pos.ne').symm
  have h2400 : 2400 / Real.log (A : ℝ) = 3 * (800 / Real.log (A : ℝ)) := by ring
  have h800B_nn : 0 ≤ 800 / Real.log (B : ℝ) := by positivity
  have hsum_main' :
      ∑ k ∈ Finset.Ioc A (B - 1), mertensS_ap a k * (f k - f (k + 1)) ≤
      (1 / 10 : ℝ) * (Real.log (Real.log (B : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ))) +
      (800 / Real.log ((A + 1 : ℕ) : ℝ) - 800 / Real.log (B : ℝ)) := by
    have h800_eq : 800 * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) =
        800 / Real.log ((A + 1 : ℕ) : ℝ) - 800 / Real.log (B : ℝ) := by ring
    linarith
  linarith

/-- Mertens' theorem in arithmetic progressions mod `11`:
    for `a ∈ {1, 10}` and any `ε > 0`, eventually
    `∑_{64√T ≤ p ≤ 22T, p % 11 = a} 1/p ≤ (1 / 10) * log 2 + ε`. -/
theorem mertens_ap_mod11_le {a : ℕ} (ha : a = 1 ∨ a = 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℝ, ∀ T : ℝ, T0 ≤ T →
      ∑ p ∈ (Finset.Icc ⌈64 * Real.sqrt T⌉₊ ⌊22 * T⌋₊).filter (fun p => p.Prime ∧ p % 11 = a),
        (1 / (p : ℝ)) ≤
      (1 / 10 : ℝ) * Real.log 2 + ε := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl <;> norm_num
  have ha10 : a ≤ 10 := by rcases ha with rfl | rfl <;> norm_num
  have h1e_pos : 0 < 1 - Real.exp (-(5 * ε)) := by
    have : Real.exp (-(5 * ε)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let L0 : ℝ := max 100 (max (19200 / ε) (4 * Real.log 22 / (1 - Real.exp (-(5 * ε)))))
  refine ⟨Real.exp L0, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlogT : L0 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos L0) hT
    rwa [Real.log_exp] at this
  have hlogT_ge100 : 100 ≤ Real.log T := (le_max_left _ _).trans hlogT
  have hL_err : 19200 / ε ≤ Real.log T := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogT
  have hL_rat : 4 * Real.log 22 / (1 - Real.exp (-(5 * ε))) ≤ Real.log T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogT
  set A : ℕ := ⌈64 * Real.sqrt T⌉₊ - 1
  set B : ℕ := ⌊22 * T⌋₊
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hT_ge100 : 100 ≤ T := by
    have : Real.log 100 ≤ Real.log T := by
      have : Real.log (100 : ℝ) ≤ 99 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]
      linarith
    exact (Real.log_le_log_iff (by norm_num) hT_pos).mp this
  have h64_ge3 : 3 ≤ ⌈64 * Real.sqrt T⌉₊ := by
    have hsqrt_ge1 : 1 ≤ Real.sqrt T := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hreal : (3 : ℝ) ≤ (⌈64 * Real.sqrt T⌉₊ : ℝ) :=
      (by linarith : (3 : ℝ) ≤ 64 * Real.sqrt T).trans (Nat.le_ceil _)
    exact_mod_cast hreal
  have hA2 : 2 ≤ A := by omega
  have hA_ge_sqrt : Real.sqrt T ≤ (A : ℝ) := by
    have h1 : 64 * Real.sqrt T ≤ (⌈64 * Real.sqrt T⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (A : ℝ) = (⌈64 * Real.sqrt T⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ⌈64 * Real.sqrt T⌉₊), Nat.cast_one]
    have hsqrt_ge1 : 1 ≤ Real.sqrt T := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hlogA_half : (1 / 2 : ℝ) * Real.log T ≤ Real.log (A : ℝ) := by
    have := Real.log_le_log hsqrt_pos hA_ge_sqrt
    rw [Real.log_sqrt hT_pos.le] at this
    linarith
  have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
  have hB_le : (B : ℝ) ≤ 22 * T := Nat.floor_le (by positivity)
  have hAB : A < B := by
    have hB_gt : 22 * T - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
    have hA_le : (A : ℝ) ≤ 64 * Real.sqrt T := by
      have h1 : (⌈64 * Real.sqrt T⌉₊ : ℝ) < 64 * Real.sqrt T + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (A : ℝ) = (⌈64 * Real.sqrt T⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ ⌈64 * Real.sqrt T⌉₊), Nat.cast_one]
      linarith
    have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
    have hsqrt_ge10 : 10 ≤ Real.sqrt T := by
      rw [show (10 : ℝ) = Real.sqrt 100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT_ge100
    have hAB_r : (A : ℝ) < (B : ℝ) := by nlinarith
    exact_mod_cast hAB_r
  have hset : Finset.Icc ⌈64 * Real.sqrt T⌉₊ B = Finset.Ioc A B := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hset]
  have hm := mertens_ap_interval_bound ha1 ha10 hA2 hAB
  have herr : 2400 / Real.log (A : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hlogA_pos]
    have h1 : 19200 ≤ Real.log T * ε := (div_le_iff₀ hε).mp hL_err
    nlinarith
  have hlogB_hi : Real.log (B : ℝ) ≤ Real.log T + Real.log 22 := by
    have := Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) hB_le
    rw [Real.log_mul (by norm_num) hT_pos.ne'] at this
    linarith
  have hratio : Real.log (B : ℝ) / Real.log (A : ℝ) ≤ 2 * Real.exp (5 * ε) := by
    have hlow : (1 / 2 : ℝ) * Real.exp (-(5 * ε)) * (Real.log T + Real.log 22) ≤
        Real.log (A : ℝ) := by
      have h1 : 4 * Real.log 22 ≤ Real.log T * (1 - Real.exp (-(5 * ε))) :=
        (div_le_iff₀ h1e_pos).mp hL_rat
      have hln22 : 0 < Real.log 22 := Real.log_pos (by norm_num)
      have hexp_pos : 0 < Real.exp (-(5 * ε)) := Real.exp_pos _
      nlinarith
    have hlow_pos : 0 < (1 / 2 : ℝ) * Real.exp (-(5 * ε)) * (Real.log T + Real.log 22) := by
      have hln22 : 0 < Real.log 22 := Real.log_pos (by norm_num)
      positivity
    calc Real.log (B : ℝ) / Real.log (A : ℝ)
        ≤ (Real.log T + Real.log 22) / ((1 / 2 : ℝ) * Real.exp (-(5 * ε)) * (Real.log T + Real.log 22)) :=
          div_le_div₀ (by have := Real.log_pos (by norm_num : (1 : ℝ) < 22); linarith)
            hlogB_hi hlow_pos hlow
      _ = 2 * Real.exp (5 * ε) := by
          rw [Real.exp_neg]
          have hln_ne : Real.log T + Real.log 22 ≠ 0 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 22); linarith
          have he_ne : Real.exp (5 * ε) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hln_ne, he_ne]
  have hlog_ratio : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤ Real.log 2 + 5 * ε := by
    have hB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    have := Real.log_le_log (div_pos hB_pos hlogA_pos) hratio
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at this
    exact this
  linarith

end

end Erdos727
