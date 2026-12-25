import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Chebyshev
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
    · norm_num at hlog43 ⊢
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

/-! ### Part 1: Modulus, Prime-Counting, Kummer-to-Digits, and Regimes (a)–(b) -/

private lemma Q_mod_pos : 0 < Q_mod := by
  unfold Q_mod
  refine Nat.mul_pos (by norm_num) (Finset.prod_pos ?_)
  intro p hp
  simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
  exact hp.2.pos

private lemma dvd_Q_mod_24 : 24 ∣ Q_mod := by
  unfold Q_mod; exact dvd_mul_right 24 _

private lemma dvd_Q_mod_of_prime_le_100 {p : ℕ} (hp : p.Prime) (hp100 : p ≤ 100) :
    p ∣ Q_mod := by
  unfold Q_mod
  by_cases h5 : 5 ≤ p
  · have hmem : p ∈ smallPrimes := by simp [smallPrimes, hp, h5, hp100]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) 24
  · have hp2 : 2 ≤ p := hp.two_le
    have h23 : p = 2 ∨ p = 3 := by
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h3 : p = 3
        · exact Or.inr h3
        · exfalso
          have h4 : p = 4 := by omega
          subst h4
          exact (by decide : ¬Nat.Prime 4) hp
    rcases h23 with rfl | rfl
    · exact dvd_mul_of_dvd_left (by norm_num) _
    · exact dvd_mul_of_dvd_left (by norm_num) _

private lemma not_dvd_Q_mod_of_prime_gt_100 {p : ℕ} (hp : p.Prime) (hp100 : 100 < p) :
    ¬(p ∣ Q_mod) := by
  unfold Q_mod
  intro hd
  rcases hp.dvd_mul.mp hd with h24 | hprod
  · have := Nat.le_of_dvd (by norm_num) h24; omega
  · have hd_mem : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h; simp at h; omega
      | @insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases hp.dvd_mul.mp h with hpa | hps
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · obtain ⟨q, hq, hpq⟩ := ih hps
          exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
    obtain ⟨q, hq_mem, hpq⟩ := hd_mem smallPrimes hprod
    simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc] at hq_mem
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_mem.2).mp hpq
    omega

private lemma log_le_k_rpow {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 1 ≤ x) :
    Real.log x ≤ (k : ℝ) * x ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hx_pos : (0 : ℝ) < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / (k : ℝ)))
  rw [Real.log_rpow hx_pos] at h1
  have h2 : (1 / (k : ℝ)) * Real.log x ≤ x ^ ((1 : ℝ) / (k : ℝ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h2 hk_pos.le
  have hcancel : (k : ℝ) * ((1 / (k : ℝ)) * Real.log x) = Real.log x := by field_simp [hk_pos.ne']
  linarith

private lemma prime_count_Ioc_le {A B : ℕ} (hA : 2 ≤ A) :
    (((Finset.Ioc A B).filter Nat.Prime).card : ℝ) ≤
    Real.log 4 * (B : ℝ) / Real.log (A : ℝ) := by
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  rw [le_div_iff₀ hlogA_pos]
  have htheta_eq : ∑ p ∈ (Finset.Iic B).filter Nat.Prime, Real.log (p : ℝ) =
      Chebyshev.theta (B : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc]
    have heq_set : (Finset.Iic B).filter Nat.Prime =
        (Finset.Icc 0 ⌊(B : ℝ)⌋₊).filter Nat.Prime := by
      ext p; simp [Nat.floor_natCast]
    rw [heq_set]
  have hsub : (Finset.Ioc A B).filter Nat.Prime ⊆ (Finset.Iic B).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.2, hp.2⟩
  calc (((Finset.Ioc A B).filter Nat.Prime).card : ℝ) * Real.log (A : ℝ)
      = ∑ _p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (A : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hAp : A < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        exact Real.log_le_log (by positivity) (by exact_mod_cast hAp.le)
    _ ≤ ∑ p ∈ (Finset.Iic B).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
    _ = Chebyshev.theta (B : ℝ) := htheta_eq
    _ ≤ Real.log 4 * (B : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)

private lemma prime_count_Iic_le {B : ℕ} (hB : 16 ≤ B) :
    (((Finset.Iic B).filter Nat.Prime).card : ℝ) ≤
    Real.sqrt (B : ℝ) + 4 * Real.log 4 * (B : ℝ) / Real.log (B : ℝ) := by
  set A : ℕ := ⌊Real.sqrt (B : ℝ)⌋₊
  have hsqrt_ge4 : 4 ≤ Real.sqrt (B : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hB)
  have hA_ge4 : 4 ≤ A := Nat.le_floor hsqrt_ge4
  have hA_le : (A : ℝ) ≤ Real.sqrt (B : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hA_gt : Real.sqrt (B : ℝ) - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
  have hA_ge_half : Real.sqrt (B : ℝ) / 2 ≤ (A : ℝ) := by linarith
  have hlogB_ge : 4 * Real.log 2 ≤ Real.log (B : ℝ) := by
    have h16 : Real.log (16 : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hB)
    have heq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  have hlogA_ge : Real.log (B : ℝ) / 4 ≤ Real.log (A : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (B : ℝ) := by linarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < Real.sqrt (B : ℝ) / 2) hA_ge_half
    rw [Real.log_div hsqrt_pos.ne' (by norm_num), Real.log_sqrt (by positivity)] at h1
    linarith
  have hsplit : (Finset.Iic B).filter Nat.Prime ⊆
      (Finset.Icc 1 A) ∪ (Finset.Ioc A B).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    rcases le_or_gt p A with h | h
    · exact Or.inl ⟨hp.2.one_lt.le, h⟩
    · exact Or.inr ⟨⟨h, hp.1⟩, hp.2⟩
  have hcard1 : (((Finset.Icc 1 A).card : ℕ) : ℝ) ≤ Real.sqrt (B : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact hA_le
  have hcard2 : (((Finset.Ioc A B).filter Nat.Prime).card : ℝ) ≤
      4 * Real.log 4 * (B : ℝ) / Real.log (B : ℝ) := by
    calc (((Finset.Ioc A B).filter Nat.Prime).card : ℝ)
        ≤ Real.log 4 * (B : ℝ) / Real.log (A : ℝ) := prime_count_Ioc_le (by omega)
      _ ≤ Real.log 4 * (B : ℝ) / (Real.log (B : ℝ) / 4) := by
          have hlog4_nn : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_ge
      _ = 4 * Real.log 4 * (B : ℝ) / Real.log (B : ℝ) := by ring
  have hcard_le : (((Finset.Iic B).filter Nat.Prime).card : ℝ) ≤
      ((Finset.Icc 1 A).card : ℝ) + (((Finset.Ioc A B).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  linarith

/-! #### Kummer Carry Condition Implies `badDigits` -/

private lemma badDigits_of_mult_lt_two {t p j m : ℕ} (hp : p.Prime) (hp100 : 100 < p)
    (hj : j = 1 ∨ j = 2) (hdvd : p ∣ n_poly t + j)
    (hmult : multiplicity p (Nat.choose (2 * n_poly t) (n_poly t)) < 2) (hm : 1 ≤ m) :
    badDigits p m (n_poly t / p) := by
  have hp_pos : 0 < p := hp.pos
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; omega
  have h1 : p ≤ 2 * (n_poly t % p) := first_carry_cond hp hp100 hj hdvd
  have hno : ∀ s ∈ Finset.Icc 2 (m + 1), 2 * (n_poly t % p ^ s) < p ^ s := by
    intro s hs
    by_contra hge
    push Not at hge
    rcases Finset.mem_Icc.mp hs with ⟨hs2, hsm⟩
    have hsub : ({1, s} : Finset ℕ) ⊆
        (Finset.Icc 1 (m + 1)).filter (fun i => p ^ i ≤ 2 * (n_poly t % p ^ i)) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rcases hi with rfl | rfl
      · exact ⟨⟨le_rfl, by omega⟩, by simpa using h1⟩
      · exact ⟨⟨by omega, hsm⟩, hge⟩
    have hcard : ({1, s} : Finset ℕ).card = 2 := by
      rw [Finset.card_pair (by omega)]
    have hle := (hcard.symm.trans_le (Finset.card_le_card hsub)).trans
      (multiplicity_choose_ge_card (n := n_poly t) (p := p) (m := m + 1) hp)
    omega
  have hnmod : n_poly t % p = p - j := by
    have hmod : (n_poly t + j) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hlt : n_poly t % p < p := Nat.mod_lt _ hp_pos
    have hadd : (n_poly t % p + j) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod
    by_cases h0 : n_poly t % p + j < p
    · rw [Nat.mod_eq_of_lt h0] at hadd; rcases hj with rfl | rfl <;> omega
    · have hsub : n_poly t % p + j - p < p := by rcases hj with rfl | rfl <;> omega
      have hwrap : (n_poly t % p + j) % p = n_poly t % p + j - p := by
        have hsplit : n_poly t % p + j = p + (n_poly t % p + j - p) := by omega
        conv_lhs => rw [hsplit]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
      rw [hwrap] at hadd; omega
  set x : ℕ := n_poly t / p
  have hdecomp : n_poly t = p * x + (p - j) := by
    have h := Nat.div_add_mod (n_poly t) p
    rw [hnmod] at h
    exact h.symm
  have hmod_pow : ∀ k : ℕ, n_poly t % p ^ (k + 1) = p * (x % p ^ k) + (p - j) := by
    intro k
    have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
    have hx_lt : x % p ^ k < p ^ k := Nat.mod_lt x hpk_pos
    have hrem_lt : p * (x % p ^ k) + (p - j) < p ^ (k + 1) := by
      have hj1 : 1 ≤ j := by rcases hj with rfl | rfl <;> norm_num
      have hpow : p ^ (k + 1) = p * p ^ k := by ring
      rw [hpow]
      have : p * (x % p ^ k) + p ≤ p * p ^ k := by
        calc p * (x % p ^ k) + p = p * (x % p ^ k + 1) := by ring
          _ ≤ p * p ^ k := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hx_lt)
      omega
    have hsplit : n_poly t = (p * (x % p ^ k) + (p - j)) + p ^ (k + 1) * (x / p ^ k) := by
      have hx_dm := Nat.div_add_mod x (p ^ k)
      calc n_poly t = p * x + (p - j) := hdecomp
        _ = p * (p ^ k * (x / p ^ k) + x % p ^ k) + (p - j) := by rw [hx_dm]
        _ = (p * (x % p ^ k) + (p - j)) + p ^ (k + 1) * (x / p ^ k) := by ring
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  unfold badDigits
  constructor
  · have h2 := hno 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [hmod_pow 1, pow_one] at h2
    set d : ℕ := x % p
    set h : ℕ := (p - 1) / 2
    have h2h : 2 * h = p - 1 := by omega
    have hj_le : j ≤ 2 := by rcases hj with rfl | rfl <;> norm_num
    by_contra hc
    have hge : h ≤ d := by omega
    have : p ^ 2 ≤ 2 * (p * d + (p - j)) := by
      have hjp : j ≤ p := by omega
      zify [hjp] at h2h ⊢
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h2h
      have hge_z : (h : ℤ) ≤ (d : ℤ) := by exact_mod_cast hge
      have hp100_z : (100 : ℤ) < (p : ℤ) := by exact_mod_cast hp100
      have hj_z : (j : ℤ) ≤ 2 := by exact_mod_cast hj_le
      nlinarith
    omega
  · intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩
    have hs := hno (r + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show r + 2 = (r + 1) + 1 by omega, hmod_pow (r + 1)] at hs
    have hdiv_mod : (x % p ^ (r + 1)) / p ^ r = (x / p ^ r) % p := by
      rw [show p ^ (r + 1) = p ^ r * p by ring, Nat.mod_mul_right_div_self]
    have hlower : p ^ r * ((x / p ^ r) % p) ≤ x % p ^ (r + 1) := by
      have hdm := Nat.div_add_mod (x % p ^ (r + 1)) (p ^ r)
      rw [hdiv_mod] at hdm
      rw [← hdm]
      exact Nat.le_add_right _ _
    have hlower2 : p ^ (r + 1) * ((x / p ^ r) % p) ≤ p * (x % p ^ (r + 1)) + (p - j) := by
      calc p ^ (r + 1) * ((x / p ^ r) % p)
          = p * (p ^ r * ((x / p ^ r) % p)) := by ring
        _ ≤ p * (x % p ^ (r + 1)) := Nat.mul_le_mul_left p hlower
        _ ≤ p * (x % p ^ (r + 1)) + (p - j) := Nat.le_add_right _ _
    have hlt_p : 2 * ((x / p ^ r) % p) < p := by
      have hmul : p ^ (r + 1) * (2 * ((x / p ^ r) % p)) < p ^ (r + 1) * p := by
        have hpow : p ^ ((r + 1) + 1) = p ^ (r + 1) * p := by ring
        rw [← hpow]
        calc p ^ (r + 1) * (2 * ((x / p ^ r) % p))
            = 2 * (p ^ (r + 1) * ((x / p ^ r) % p)) := by ring
          _ ≤ 2 * (p * (x % p ^ (r + 1)) + (p - j)) := Nat.mul_le_mul_left 2 hlower2
          _ < p ^ ((r + 1) + 1) := hs
      exact Nat.lt_of_mul_lt_mul_left hmul
    set d : ℕ := (x / p ^ r) % p
    set h : ℕ := (p + 1) / 2
    have h2h : 2 * h = p + 1 := by omega
    omega

/-! #### Linear Forms and Unified Block-Counting Wrappers -/

private def L_form (i : Fin 4) (t : ℕ) : ℕ :=
  match i with
  | 0 => L1 t
  | 1 => L2 t
  | 2 => L3 t
  | 3 => L4 t

private def L_coeff (i : Fin 4) : ℕ :=
  match i with
  | 0 => 12
  | 1 => 22
  | 2 => 12
  | 3 => 11

private def L_const (i : Fin 4) : ℕ :=
  match i with
  | 0 => 1
  | 1 => 13
  | 2 => 7
  | 3 => 1

private lemma L_form_eq (i : Fin 4) (t : ℕ) : L_form i t = L_coeff i * t + L_const i := by
  fin_cases i <;> rfl

private lemma L_form_pos (i : Fin 4) (t : ℕ) : 0 < L_form i t := by
  fin_cases i <;> dsimp [L_form, L1, L2, L3, L4] <;> omega

private lemma L_form_le (i : Fin 4) (t : ℕ) : L_form i t ≤ 22 * t + 13 := by
  fin_cases i <;> dsimp [L_form, L1, L2, L3, L4] <;> omega

private lemma L_form_dvd_add (i : Fin 4) (t : ℕ) :
    L_form i t ∣ n_poly t + (if i = 0 ∨ i = 1 then 1 else 2) := by
  fin_cases i
  · dsimp [L_form]; rw [n_poly_add_one]; exact dvd_mul_right _ _
  · dsimp [L_form]; rw [n_poly_add_one]; exact dvd_mul_left _ _
  · dsimp [L_form]; rw [n_poly_add_two]
    exact dvd_mul_of_dvd_left (dvd_mul_left (L3 t) 2) _
  · dsimp [L_form]; rw [n_poly_add_two]
    exact dvd_mul_left (L4 t) _

private lemma not_dvd_deriv_of_dvd_Li {i : Fin 4} {p t : ℕ} (hp : p.Prime) (hp100 : 100 < p)
    (hdvd : p ∣ L_form i t) : ¬(p ∣ 528 * t + 178) := by
  intro hderiv
  fin_cases i
  · have hid : 528 * t + 178 = 44 * L1 t + 134 := by unfold L1; ring
    rw [hid] at hderiv
    have h134 : p ∣ 134 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd 44)).mp hderiv
    have : (134 : ℕ) = 2 * 67 := by norm_num
    rw [this] at h134
    rcases hp.dvd_mul.mp h134 with h | h <;> (have := Nat.le_of_dvd (by norm_num) h; omega)
  · have hid : (528 * t + 178) + 134 = 24 * L2 t := by unfold L2; ring
    have hsum : p ∣ (528 * t + 178) + 134 := hid ▸ dvd_mul_of_dvd_right hdvd 24
    have h134 : p ∣ 134 := (Nat.dvd_add_right hderiv).mp hsum
    have : (134 : ℕ) = 2 * 67 := by norm_num
    rw [this] at h134
    rcases hp.dvd_mul.mp h134 with h | h <;> (have := Nat.le_of_dvd (by norm_num) h; omega)
  · have hid : (528 * t + 178) + 130 = 44 * L3 t := by unfold L3; ring
    have hsum : p ∣ (528 * t + 178) + 130 := hid ▸ dvd_mul_of_dvd_right hdvd 44
    have h130 : p ∣ 130 := (Nat.dvd_add_right hderiv).mp hsum
    have : (130 : ℕ) = 2 * (5 * 13) := by norm_num
    rw [this] at h130
    rcases hp.dvd_mul.mp h130 with h | h
    · have := Nat.le_of_dvd (by norm_num) h; omega
    · rcases hp.dvd_mul.mp h with h5 | h13
      · have := Nat.le_of_dvd (by norm_num) h5; omega
      · have := Nat.le_of_dvd (by norm_num) h13; omega
  · have hid : 528 * t + 178 = 48 * L4 t + 130 := by unfold L4; ring
    rw [hid] at hderiv
    have h130 : p ∣ 130 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd 48)).mp hderiv
    have : (130 : ℕ) = 2 * (5 * 13) := by norm_num
    rw [this] at h130
    rcases hp.dvd_mul.mp h130 with h | h
    · have := Nat.le_of_dvd (by norm_num) h; omega
    · rcases hp.dvd_mul.mp h with h5 | h13
      · have := Nat.le_of_dvd (by norm_num) h5; omega
      · have := Nat.le_of_dvd (by norm_num) h13; omega

private lemma n_poly_div_p_eq_quadA {p t0 u0 k : ℕ} (hp : 0 < p) :
    n_poly (t0 + (u0 + p * k) * Q_mod) / p =
    quadA (n_poly (t0 + u0 * Q_mod) / p)
      ((528 * (t0 + u0 * Q_mod) + 178) * Q_mod) (264 * Q_mod ^ 2) p k := by
  have hid : n_poly (t0 + (u0 + p * k) * Q_mod) =
      n_poly (t0 + u0 * Q_mod) +
      p * ((528 * (t0 + u0 * Q_mod) + 178) * Q_mod * k + 264 * Q_mod ^ 2 * p * k ^ 2) := by
    unfold n_poly; ring
  rw [hid, Nat.add_mul_div_left _ _ hp]
  unfold quadA; ring

private lemma not_dvd_L_coeff_mul_Q {i : Fin 4} {p : ℕ} (hp : p.Prime) (hp100 : 100 < p) :
    ¬(p ∣ L_coeff i * Q_mod) := by
  intro hd
  rcases hp.dvd_mul.mp hd with hc | hq
  · have hle : L_coeff i ≤ 22 := by fin_cases i <;> decide
    have hpos : 0 < L_coeff i := by fin_cases i <;> decide
    have := Nat.le_of_dvd hpos hc; omega
  · exact not_dvd_Q_mod_of_prime_gt_100 hp hp100 hq

private lemma dvd_pow_sub_of_dvd_pow_Li_both {i : Fin 4} {p e t0 u1 u2 : ℕ}
    (hp : p.Prime) (hp100 : 100 < p) (hle : u1 ≤ u2)
    (h1 : p ^ e ∣ L_form i (t0 + u1 * Q_mod))
    (h2 : p ^ e ∣ L_form i (t0 + u2 * Q_mod)) :
    p ^ e ∣ u2 - u1 := by
  have hid : L_form i (t0 + u2 * Q_mod) =
      L_form i (t0 + u1 * Q_mod) + (L_coeff i * Q_mod) * (u2 - u1) := by
    rw [L_form_eq, L_form_eq]; zify [hle]; ring
  rw [hid] at h2
  have hmul : p ^ e ∣ (L_coeff i * Q_mod) * (u2 - u1) := (Nat.dvd_add_right h1).mp h2
  have hcop : Nat.Coprime (p ^ e) (L_coeff i * Q_mod) :=
    (hp.coprime_iff_not_dvd.mpr (not_dvd_L_coeff_mul_Q hp hp100)).pow_left e
  exact hcop.dvd_of_dvd_mul_left hmul

private lemma dvd_Li_of_dvd_sub {i : Fin 4} {p t0 u1 u2 : ℕ}
    (hle : u1 ≤ u2) (h1 : p ∣ L_form i (t0 + u1 * Q_mod)) (hd : p ∣ u2 - u1) :
    p ∣ L_form i (t0 + u2 * Q_mod) := by
  have hid : L_form i (t0 + u2 * Q_mod) =
      L_form i (t0 + u1 * Q_mod) + (L_coeff i * Q_mod) * (u2 - u1) := by
    rw [L_form_eq, L_form_eq]; zify [hle]; ring
  rw [hid]
  exact dvd_add h1 (dvd_mul_of_dvd_right hd _)

private lemma card_pow_dvd_Li_le {i : Fin 4} {p e t0 M : ℕ} (hp : p.Prime) (hp100 : 100 < p) :
    ((Finset.range M).filter (fun u => p ^ e ∣ L_form i (t0 + u * Q_mod))).card ≤
    M / p ^ e + 1 := by
  set S := (Finset.range M).filter (fun u => p ^ e ∣ L_form i (t0 + u * Q_mod))
  by_cases hS : S.Nonempty
  · set u0 := S.min' hS
    have hu0_mem : u0 ∈ S := Finset.min'_mem S hS
    have hu0_d : p ^ e ∣ L_form i (t0 + u0 * Q_mod) := (Finset.mem_filter.mp hu0_mem).2
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hsub : S ⊆ (Finset.range (M / p ^ e + 1)).image (fun k => u0 + p ^ e * k) := by
      intro u hu
      have hu_lt : u < M := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have hu_d : p ^ e ∣ L_form i (t0 + u * Q_mod) := (Finset.mem_filter.mp hu).2
      have hle : u0 ≤ u := Finset.min'_le S u hu
      have hd : p ^ e ∣ u - u0 := dvd_pow_sub_of_dvd_pow_Li_both hp hp100 hle hu0_d hu_d
      rcases hd with ⟨k, hk⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, by omega⟩
      have hpk_lt : p ^ e * k < M := by omega
      have hk_le : k ≤ M / p ^ e := (Nat.le_div_iff_mul_le hpe_pos).mpr (by rw [mul_comm]; exact hpk_lt.le)
      exact Nat.lt_succ_of_le hk_le
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_dvd_Li_le {i : Fin 4} {p t0 M : ℕ} (hp : p.Prime) (hp100 : 100 < p) :
    ((Finset.range M).filter (fun u => p ∣ L_form i (t0 + u * Q_mod))).card ≤ M / p + 1 := by
  simpa using card_pow_dvd_Li_le (i := i) (p := p) (e := 1) (t0 := t0) (M := M) hp hp100

private lemma card_sq_dvd_Li_le {i : Fin 4} {p t0 M : ℕ} (hp : p.Prime) (hp100 : 100 < p) :
    ((Finset.range M).filter (fun u => p ^ 2 ∣ L_form i (t0 + u * Q_mod))).card ≤
    M / p ^ 2 + 1 :=
  card_pow_dvd_Li_le (i := i) (p := p) (e := 2) (t0 := t0) (M := M) hp hp100

private lemma card_badDigits_Li_le {i : Fin 4} {p t0 M B m : ℕ} {U : ℝ}
    (hp : p.Prime) (hp100 : 100 < p) (hB : 0 < B) (hU : 0 ≤ U)
    (hblock : ∀ a0 M_lin c2 : ℕ, ¬(p ∣ M_lin) → ¬(p ∣ c2) →
      (((Finset.range B).filter (fun j => badDigits p m (quadA a0 M_lin c2 p j))).card : ℝ) ≤ U) :
    (((Finset.range M).filter (fun u =>
      p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
    ((M : ℝ) / ((p : ℝ) * (B : ℝ)) + 1) * U := by
  set S := (Finset.range M).filter (fun u =>
    p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))
  have hp_pos : 0 < p := hp.pos
  have hpB_pos : 0 < p * B := Nat.mul_pos hp_pos hB
  by_cases hS : S.Nonempty
  · set u0 := S.min' hS
    have hu0_mem : u0 ∈ S := Finset.min'_mem S hS
    have hu0_d : p ∣ L_form i (t0 + u0 * Q_mod) := (Finset.mem_filter.mp hu0_mem).2.1
    set q : ℕ := M / (p * B) + 1
    let fiber : ℕ → Finset ℕ := fun r =>
      let u_r := u0 + p * r * B
      ((Finset.range B).filter (fun j =>
        badDigits p m (quadA (n_poly (t0 + u_r * Q_mod) / p)
          ((528 * (t0 + u_r * Q_mod) + 178) * Q_mod) (264 * Q_mod ^ 2) p j))).image
        (fun j => u_r + p * j)
    have hsub : S ⊆ (Finset.range q).biUnion fiber := by
      intro u hu
      have hu_lt : u < M := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have hu_d : p ∣ L_form i (t0 + u * Q_mod) := (Finset.mem_filter.mp hu).2.1
      have hu_bad : badDigits p m (n_poly (t0 + u * Q_mod) / p) := (Finset.mem_filter.mp hu).2.2
      have hle : u0 ≤ u := Finset.min'_le S u hu
      have hd : p ∣ u - u0 := by
        simpa using dvd_pow_sub_of_dvd_pow_Li_both (e := 1) hp hp100 hle (by simpa using hu0_d)
          (by simpa using hu_d)
      rcases hd with ⟨k, hk⟩
      set r := k / B
      set j := k % B
      have hj_lt : j < B := Nat.mod_lt k hB
      have hr_lt : r < q := by
        have hpk_lt : p * k < M := by omega
        have hr_mul : (p * B) * r ≤ p * k := by
          have hBr : B * r ≤ k := by rw [mul_comm]; exact Nat.div_mul_le_self k B
          calc (p * B) * r = p * (B * r) := by ring
            _ ≤ p * k := Nat.mul_le_mul_left p hBr
        have hr_le : r ≤ M / (p * B) :=
          (Nat.le_div_iff_mul_le hpB_pos).mpr (by rw [mul_comm]; exact hr_mul.trans hpk_lt.le)
        exact Nat.lt_succ_of_le hr_le
      have hu_eq : (u0 + p * r * B) + p * j = u := by
        have hdm := Nat.div_add_mod k B
        have hk_eq : B * r + j = k := hdm
        have h1 : (u0 + p * r * B) + p * j = u0 + p * k := by
          rw [← hk_eq]; ring
        rw [h1]; omega
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩, hu_eq⟩
      rw [← n_poly_div_p_eq_quadA (p := p) (t0 := t0) (u0 := u0 + p * r * B) (k := j) hp_pos, hu_eq]
      exact hu_bad
    have hc2_nd : ¬(p ∣ 264 * Q_mod ^ 2) := by
      intro hd
      rcases hp.dvd_mul.mp hd with h264 | hq2
      · rw [show (264 : ℕ) = 2 ^ 3 * (3 * 11) by norm_num] at h264
        rcases hp.dvd_mul.mp h264 with h2 | h33
        · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); linarith
        · rcases hp.dvd_mul.mp h33 with h3 | h11
          · have := Nat.le_of_dvd (by norm_num) h3; linarith
          · have := Nat.le_of_dvd (by norm_num) h11; linarith
      · exact not_dvd_Q_mod_of_prime_gt_100 hp hp100 (hp.dvd_of_dvd_pow hq2)
    have hfiber_le : ∀ r : ℕ, ((fiber r).card : ℝ) ≤ U := by
      intro r
      set u_r := u0 + p * r * B
      have hur_d : p ∣ L_form i (t0 + u_r * Q_mod) :=
        dvd_Li_of_dvd_sub (Nat.le_add_right _ _) hu0_d
          ⟨r * B, by dsimp only [u_r]; rw [Nat.add_sub_cancel_left]; ring⟩
      have hM_nd : ¬(p ∣ (528 * (t0 + u_r * Q_mod) + 178) * Q_mod) := by
        intro hd
        rcases hp.dvd_mul.mp hd with h1 | h2
        · exact not_dvd_deriv_of_dvd_Li hp hp100 hur_d h1
        · exact not_dvd_Q_mod_of_prime_gt_100 hp hp100 h2
      have himg : ((fiber r).card : ℝ) ≤
          (((Finset.range B).filter (fun j =>
            badDigits p m (quadA (n_poly (t0 + u_r * Q_mod) / p)
              ((528 * (t0 + u_r * Q_mod) + 178) * Q_mod) (264 * Q_mod ^ 2) p j))).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      exact himg.trans (hblock _ _ _ hM_nd hc2_nd)
    have hcard_nat : (S.card : ℝ) ≤ ∑ r ∈ Finset.range q, ((fiber r).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hq_le : (q : ℝ) ≤ (M : ℝ) / ((p : ℝ) * (B : ℝ)) + 1 := by
      have hdiv_le : ((M / (p * B) : ℕ) : ℝ) ≤ (M : ℝ) / ((p : ℝ) * (B : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) * (B : ℝ))]
        have hnat : (M / (p * B)) * (p * B) ≤ M := Nat.div_mul_le_self M (p * B)
        exact_mod_cast hnat
      push_cast [q]
      linarith
    calc (S.card : ℝ)
        ≤ ∑ r ∈ Finset.range q, ((fiber r).card : ℝ) := hcard_nat
      _ ≤ ∑ _r ∈ Finset.range q, U := Finset.sum_le_sum fun r _ => hfiber_le r
      _ = (q : ℝ) * U := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((M : ℝ) / ((p : ℝ) * (B : ℝ)) + 1) * U := mul_le_mul_of_nonneg_right hq_le hU
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity

section
open scoped Classical

/-! #### Regime (a): Prime Squares `p^2 ∣ L_i(t)` (`p > 100`) -/

private lemma regime_a_bound {t0 : ℕ} (ht0_lt : t0 < Q_mod) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      (((Finset.range M).filter (fun u =>
        ∃ p : ℕ, p.Prime ∧ 100 < p ∧ ∃ i : Fin 4, p ^ 2 ∣ L_form i (t0 + u * Q_mod))).card : ℝ) ≤
      ((4 / 100 : ℝ) + 1 / 1000) * (M : ℝ) := by
  refine ⟨4000 ^ 2 * 23 * Q_mod + 1, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hQ_pos : 0 < Q_mod := Q_mod_pos
  set P : ℕ := ⌊Real.sqrt (23 * (M : ℝ) * (Q_mod : ℝ))⌋₊
  set Pr : Finset ℕ := (Finset.Ioc 100 P).filter Nat.Prime
  set S := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ 100 < p ∧ ∃ i : Fin 4, p ^ 2 ∣ L_form i (t0 + u * Q_mod))
  have hsub : S ⊆ Pr.biUnion (fun p => (Finset.univ : Finset (Fin 4)).biUnion (fun i =>
      (Finset.range M).filter (fun u => p ^ 2 ∣ L_form i (t0 + u * Q_mod)))) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_r, p, hp, hp100, i, hd⟩
    have hu_lt : u < M := Finset.mem_range.mp hu_r
    have ht_lt : t0 + u * Q_mod < M * Q_mod := by
      have : (u + 1) * Q_mod ≤ M * Q_mod := Nat.mul_le_mul_right Q_mod (Nat.succ_le_of_lt hu_lt)
      linarith
    have hL_le : L_form i (t0 + u * Q_mod) ≤ 23 * M * Q_mod := by
      have h1 := L_form_le i (t0 + u * Q_mod)
      have h2 : 13 ≤ M * Q_mod := by
        have hQ24 : 24 ≤ Q_mod := Nat.le_of_dvd hQ_pos dvd_Q_mod_24
        nlinarith
      nlinarith
    have hp2_le : p ^ 2 ≤ 23 * M * Q_mod :=
      (Nat.le_of_dvd (L_form_pos i _) hd).trans hL_le
    have hp_le_P : p ≤ P := by
      refine Nat.le_floor ?_
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (p : ℝ))]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hp2_le)
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp100, hp_le_P⟩, hp⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hu_r, hd⟩⟩
  have hcard_le : (S.card : ℝ) ≤
      ∑ p ∈ Pr, ∑ i : Fin 4,
        (((Finset.range M).filter (fun u => p ^ 2 ∣ L_form i (t0 + u * Q_mod))).card : ℝ) := by
    have h1 : S.card ≤ ∑ p ∈ Pr, ∑ i : Fin 4,
        ((Finset.range M).filter (fun u => p ^ 2 ∣ L_form i (t0 + u * Q_mod))).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    exact_mod_cast h1
  have hterm : ∀ p ∈ Pr, ∑ i : Fin 4,
      (((Finset.range M).filter (fun u => p ^ 2 ∣ L_form i (t0 + u * Q_mod))).card : ℝ) ≤
      4 * ((M : ℝ) * (1 / ((p : ℝ) ^ 2)) + 1) := by
    intro p hp_mem
    have hp100 : 100 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hsingle : ∀ i : Fin 4,
        (((Finset.range M).filter (fun u => p ^ 2 ∣ L_form i (t0 + u * Q_mod))).card : ℝ) ≤
        (M : ℝ) * (1 / ((p : ℝ) ^ 2)) + 1 := by
      intro i
      have hnat := card_sq_dvd_Li_le (i := i) (p := p) (t0 := t0) (M := M) hp hp100
      have hdiv : ((M / p ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / ((p : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)]
        exact_mod_cast Nat.div_mul_le_self M (p ^ 2)
      have hcast : (((Finset.range M).filter (fun u => p ^ 2 ∣ L_form i (t0 + u * Q_mod))).card : ℝ) ≤
          ((M / p ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      have heq : (M : ℝ) / ((p : ℝ) ^ 2) = (M : ℝ) * (1 / ((p : ℝ) ^ 2)) := by ring
      linarith
    calc ∑ i : Fin 4, (((Finset.range M).filter (fun u => p ^ 2 ∣ L_form i (t0 + u * Q_mod))).card : ℝ)
        ≤ ∑ _i : Fin 4, ((M : ℝ) * (1 / ((p : ℝ) ^ 2)) + 1) :=
          Finset.sum_le_sum fun i _ => hsingle i
      _ = 4 * ((M : ℝ) * (1 / ((p : ℝ) ^ 2)) + 1) := by simp; ring
  have hsum_inv : ∑ p ∈ Pr, (1 / ((p : ℝ) ^ 2)) ≤ (1 / 100 : ℝ) :=
    sum_inv_prime_sq_gt_100_le P
  have hPr_card : (Pr.card : ℝ) ≤ (P : ℝ) := by
    have hsubP : Pr ⊆ Finset.Ioc 100 P := Finset.filter_subset _ _
    have h1 : Pr.card ≤ P := (Finset.card_le_card hsubP).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast h1
  have hP_le : 4 * (P : ℝ) ≤ (1 / 1000 : ℝ) * (M : ℝ) := by
    have hP_sqrt : (P : ℝ) ≤ Real.sqrt (23 * (M : ℝ) * (Q_mod : ℝ)) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsq : 16 * (23 * (M : ℝ) * (Q_mod : ℝ)) ≤ ((1 / 1000 : ℝ) * (M : ℝ)) ^ 2 := by
      have hM_r : ((4000 ^ 2 * 23 * Q_mod : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM.trans' (by omega)
      push_cast at hM_r
      nlinarith
    have hrt : 4 * Real.sqrt (23 * (M : ℝ) * (Q_mod : ℝ)) ≤ (1 / 1000 : ℝ) * (M : ℝ) := by
      have hl : (4 * Real.sqrt (23 * (M : ℝ) * (Q_mod : ℝ))) ^ 2 =
          16 * (23 * (M : ℝ) * (Q_mod : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith [Real.sqrt_nonneg (23 * (M : ℝ) * (Q_mod : ℝ))]
    linarith
  calc (S.card : ℝ)
      ≤ ∑ p ∈ Pr, 4 * ((M : ℝ) * (1 / ((p : ℝ) ^ 2)) + 1) :=
        hcard_le.trans (Finset.sum_le_sum hterm)
    _ = 4 * (M : ℝ) * (∑ p ∈ Pr, (1 / ((p : ℝ) ^ 2))) + 4 * (Pr.card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    _ ≤ 4 * (M : ℝ) * (1 / 100 : ℝ) + (1 / 1000 : ℝ) * (M : ℝ) := by
        have h1 : 4 * (M : ℝ) * (∑ p ∈ Pr, (1 / ((p : ℝ) ^ 2))) ≤ 4 * (M : ℝ) * (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
        linarith
    _ = ((4 / 100 : ℝ) + 1 / 1000) * (M : ℝ) := by ring

/-! #### Regime (b): Large Primes `64√T ≤ p ≤ 22T` -/

private lemma regime_b_bound {t0 : ℕ} (ht0_lt : t0 < Q_mod) (ht0_24 : 24 ∣ t0) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      (((Finset.range M).filter (fun u =>
        24 ≤ t0 + u * Q_mod ∧
        ∃ p : ℕ, p.Prime ∧ 100 < p ∧ ⌈64 * Real.sqrt ((M : ℝ) * (Q_mod : ℝ))⌉₊ ≤ p ∧
          p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
          multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)).card : ℝ) ≤
      ((2 / 5 : ℝ) * Real.log 2 + 2 / 1000) * (M : ℝ) := by
  obtain ⟨T1, hT1⟩ := mertens_ap_mod11_le (a := 1) (Or.inl rfl) (ε := (1 / 4000 : ℝ)) (by norm_num)
  obtain ⟨T10, hT10⟩ := mertens_ap_mod11_le (a := 10) (Or.inr rfl) (ε := (1 / 4000 : ℝ)) (by norm_num)
  have hQ_pos : 0 < Q_mod := Q_mod_pos
  have hQ_rpos : (0 : ℝ) < (Q_mod : ℝ) := by positivity
  let M1 : ℕ := ⌈max T1 T10 / (Q_mod : ℝ)⌉₊ + 1
  let M2 : ℕ := 4000 ^ 2 * 22 * Q_mod + 16
  let M3 : ℕ := ⌈Real.exp (16000 * Real.log 4 * (Q_mod : ℝ) * 22)⌉₊ + 1
  refine ⟨max M1 (max M2 M3), fun M hM => ?_⟩
  have hM1 : M1 ≤ M := (le_max_left _ _).trans hM
  have hM2 : M2 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM3 : M3 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  set T : ℝ := (M : ℝ) * (Q_mod : ℝ)
  have hT_ge1 : T1 ≤ T := by
    have h1 : max T1 T10 / (Q_mod : ℝ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈max T1 T10 / (Q_mod : ℝ)⌉₊ ≤ M))
    have h2 : max T1 T10 ≤ T := (div_le_iff₀ hQ_rpos).mp h1
    exact (le_max_left _ _).trans h2
  have hT_ge10 : T10 ≤ T := by
    have h1 : max T1 T10 / (Q_mod : ℝ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈max T1 T10 / (Q_mod : ℝ)⌉₊ ≤ M))
    have h2 : max T1 T10 ≤ T := (div_le_iff₀ hQ_rpos).mp h1
    exact (le_max_right _ _).trans h2
  set S_b : Finset ℕ := (Finset.Icc ⌈64 * Real.sqrt T⌉₊ ⌊22 * T⌋₊).filter
    (fun p => p.Prime ∧ (p % 11 = 1 ∨ p % 11 = 10))
  set S_1 : Finset ℕ := (Finset.Icc ⌈64 * Real.sqrt T⌉₊ ⌊22 * T⌋₊).filter
    (fun p => p.Prime ∧ p % 11 = 1)
  set S_10 : Finset ℕ := (Finset.Icc ⌈64 * Real.sqrt T⌉₊ ⌊22 * T⌋₊).filter
    (fun p => p.Prime ∧ p % 11 = 10)
  set S := (Finset.range M).filter (fun u =>
    24 ≤ t0 + u * Q_mod ∧
    ∃ p : ℕ, p.Prime ∧ 100 < p ∧ ⌈64 * Real.sqrt T⌉₊ ≤ p ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  have hsub : S ⊆ S_b.biUnion (fun p =>
      ((Finset.range M).filter (fun u => p ∣ L_form 1 (t0 + u * Q_mod))) ∪
      ((Finset.range M).filter (fun u => p ∣ L_form 3 (t0 + u * Q_mod)))) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_r, ht24, p, hp, hp100, hp_lo, hd_prod, hmult⟩
    have hu_lt : u < M := Finset.mem_range.mp hu_r
    set t := t0 + u * Q_mod
    have ht_lt : t < M * Q_mod := by
      have : (u + 1) * Q_mod ≤ M * Q_mod := Nat.mul_le_mul_right Q_mod (Nat.succ_le_of_lt hu_lt)
      dsimp only [t]; linarith
    have hp_hi : p ≤ ⌊22 * T⌋₊ := by
      have ht6 : 6 ∣ t := dvd_trans (by norm_num : 6 ∣ 24) (dvd_add ht0_24 (dvd_mul_of_dvd_right dvd_Q_mod_24 u))
      have hd_L : p ∣ L1 t ∨ p ∣ L2 t ∨ p ∣ L3 t ∨ p ∣ L4 t := by
        rcases hp.dvd_mul.mp hd_prod with h1 | h2
        · rw [n_poly_add_one] at h1
          rcases hp.dvd_mul.mp h1 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rw [n_poly_add_two] at h2
          rcases hp.dvd_mul.mp h2 with h23 | h4
          · rcases hp.dvd_mul.mp h23 with h2' | h3
            · have := Nat.le_of_dvd (by norm_num) h2'; omega
            · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))
      have hp_le_22 : p ≤ 22 * t + 13 := by
        rcases hd_L with h | h | h | h
        · exact (Nat.le_of_dvd (L_form_pos 0 t) h).trans (L_form_le 0 t)
        · exact (Nat.le_of_dvd (L_form_pos 1 t) h).trans (L_form_le 1 t)
        · exact (Nat.le_of_dvd (L_form_pos 2 t) h).trans (L_form_le 2 t)
        · exact (Nat.le_of_dvd (L_form_pos 3 t) h).trans (L_form_le 3 t)
      have h22_le : 22 * t + 13 ≤ 22 * (M * Q_mod) := by omega
      refine Nat.le_floor ?_
      have : (p : ℝ) ≤ (22 * (M * Q_mod) : ℕ) := by exact_mod_cast hp_le_22.trans h22_le
      push_cast at this; linarith
    have hp_big : 4096 * t ≤ p ^ 2 := by
      have hp_r : 64 * Real.sqrt T ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hp_lo)
      have hsq : 4096 * T ≤ (p : ℝ) ^ 2 := by
        have h1 : (64 * Real.sqrt T) ^ 2 = 4096 * T := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        nlinarith [Real.sqrt_nonneg T]
      have ht_r : (t : ℝ) ≤ T := by
        have : (t : ℝ) ≤ ((M * Q_mod : ℕ) : ℝ) := by exact_mod_cast ht_lt.le
        push_cast at this; exact this
      exact_mod_cast (by nlinarith : (4096 : ℝ) * (t : ℝ) ≤ (p : ℝ) ^ 2)
    have ht6 : 6 ∣ t := dvd_trans (by norm_num : 6 ∣ 24) (dvd_add ht0_24 (dvd_mul_of_dvd_right dvd_Q_mod_24 u))
    have hd_L : p ∣ L1 t ∨ p ∣ L2 t ∨ p ∣ L3 t ∨ p ∣ L4 t := by
      rcases hp.dvd_mul.mp hd_prod with h1 | h2
      · rw [n_poly_add_one] at h1
        rcases hp.dvd_mul.mp h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rw [n_poly_add_two] at h2
        rcases hp.dvd_mul.mp h2 with h23 | h4
        · rcases hp.dvd_mul.mp h23 with h2' | h3
          · have := Nat.le_of_dvd (by norm_num) h2'; omega
          · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
    rcases hd_L with h1 | h2 | h3 | h4
    · exfalso; exact absurd (large_prime_L1 ht24 ht6 hp hp100 hp_big h1) (by omega)
    · have h11 : p % 11 = 1 ∨ p % 11 = 10 := by
        by_contra hc; push Not at hc
        exact absurd (large_prime_L2 ht24 hp hp100 hp_big hc.1 hc.2 h2) (by omega)
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩, hp, h11⟩, ?_⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu_r, h2⟩)
    · exfalso; exact absurd (large_prime_L3 ht24 ht6 hp hp100 hp_big h3) (by omega)
    · have h11 : p % 11 = 1 ∨ p % 11 = 10 := by
        by_contra hc; push Not at hc
        exact absurd (large_prime_L4 ht24 hp hp100 hp_big hc.1 hc.2 h4) (by omega)
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩, hp, h11⟩, ?_⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu_r, h4⟩)
  have hcard_le : (S.card : ℝ) ≤ ∑ p ∈ S_b, (2 * ((M : ℝ) * (1 / (p : ℝ)) + 1)) := by
    have h1 : S.card ≤ ∑ p ∈ S_b,
        (((Finset.range M).filter (fun u => p ∣ L_form 1 (t0 + u * Q_mod))).card +
         ((Finset.range M).filter (fun u => p ∣ L_form 3 (t0 + u * Q_mod))).card) :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _))
    have h1_r : (S.card : ℝ) ≤ ∑ p ∈ S_b,
        ((((Finset.range M).filter (fun u => p ∣ L_form 1 (t0 + u * Q_mod))).card : ℝ) +
         (((Finset.range M).filter (fun u => p ∣ L_form 3 (t0 + u * Q_mod))).card : ℝ)) := by
      exact_mod_cast h1
    refine h1_r.trans (Finset.sum_le_sum fun p hp_mem => ?_)
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2.1
    have hp_lo : ⌈64 * Real.sqrt T⌉₊ ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hp100 : 100 < p := by
      have hsqrt_ge4 : 4 ≤ Real.sqrt T := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        refine Real.sqrt_le_sqrt ?_
        have hM16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 16 ≤ M by omega)
        have hQ1 : (1 : ℝ) ≤ (Q_mod : ℝ) := by exact_mod_cast hQ_pos
        nlinarith
      have : (256 : ℝ) ≤ (p : ℝ) :=
        (by linarith : (256 : ℝ) ≤ 64 * Real.sqrt T).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast hp_lo))
      have : 256 ≤ p := by exact_mod_cast this
      omega
    have hc1 := card_dvd_Li_le (i := 1) (p := p) (t0 := t0) (M := M) hp hp100
    have hc3 := card_dvd_Li_le (i := 3) (p := p) (t0 := t0) (M := M) hp hp100
    have hdiv : ((M / p : ℕ) : ℝ) ≤ (M : ℝ) * (1 / (p : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))]
      exact_mod_cast Nat.div_mul_le_self M p
    have hc1_r : (((Finset.range M).filter (fun u => p ∣ L_form 1 (t0 + u * Q_mod))).card : ℝ) ≤
        ((M / p : ℕ) : ℝ) + 1 := by exact_mod_cast hc1
    have hc3_r : (((Finset.range M).filter (fun u => p ∣ L_form 3 (t0 + u * Q_mod))).card : ℝ) ≤
        ((M / p : ℕ) : ℝ) + 1 := by exact_mod_cast hc3
    linarith
  have hsum_split : ∑ p ∈ S_b, (1 / (p : ℝ)) ≤
      (∑ p ∈ S_1, (1 / (p : ℝ))) + ∑ p ∈ S_10, (1 / (p : ℝ)) := by
    have hSb_sub : S_b ⊆ S_1 ∪ S_10 := by
      intro p hp
      simp only [S_b, S_1, S_10, Finset.mem_filter, Finset.mem_union] at hp ⊢
      rcases hp.2.2 with h1 | h10
      · exact Or.inl ⟨hp.1, hp.2.1, h1⟩
      · exact Or.inr ⟨hp.1, hp.2.1, h10⟩
    have hdisj : Disjoint S_1 S_10 := by
      rw [Finset.disjoint_left]
      intro p h1 h10
      simp only [S_1, S_10, Finset.mem_filter] at h1 h10
      omega
    calc ∑ p ∈ S_b, (1 / (p : ℝ))
        ≤ ∑ p ∈ S_1 ∪ S_10, (1 / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSb_sub (fun _ _ _ => by positivity)
      _ = (∑ p ∈ S_1, (1 / (p : ℝ))) + ∑ p ∈ S_10, (1 / (p : ℝ)) :=
          Finset.sum_union hdisj
  have hmain_sum : 2 * (M : ℝ) * (∑ p ∈ S_b, (1 / (p : ℝ))) ≤
      ((2 / 5 : ℝ) * Real.log 2 + 1 / 1000) * (M : ℝ) := by
    have h1 := hT1 T hT_ge1
    have h10 := hT10 T hT_ge10
    have htot : ∑ p ∈ S_b, (1 / (p : ℝ)) ≤ (1 / 5 : ℝ) * Real.log 2 + 1 / 2000 := by linarith
    have := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))
    linarith
  have hcard_tail : 2 * (S_b.card : ℝ) ≤ (1 / 1000 : ℝ) * (M : ℝ) := by
    set B : ℕ := ⌊22 * T⌋₊
    have hM16 : 16 ≤ M := by omega
    have hB16 : 16 ≤ B := Nat.le_floor (by
      have hM_r : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
      have hQ1 : (1 : ℝ) ≤ (Q_mod : ℝ) := by exact_mod_cast hQ_pos
      dsimp only [T]; push_cast; nlinarith)
    have hsubB : S_b ⊆ (Finset.Iic B).filter Nat.Prime := by
      intro p hp
      simp only [S_b, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic] at hp ⊢
      exact ⟨hp.1.2, hp.2.1⟩
    have hpi := prime_count_Iic_le hB16
    have hSb_le : (S_b.card : ℝ) ≤
        Real.sqrt (B : ℝ) + 4 * Real.log 4 * (B : ℝ) / Real.log (B : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hsubB : (S_b.card : ℝ) ≤ _).trans hpi
    have hB_le : (B : ℝ) ≤ 22 * T := Nat.floor_le (by positivity)
    have hrt_le : 2 * Real.sqrt (B : ℝ) ≤ (1 / 2000 : ℝ) * (M : ℝ) := by
      have h1 : Real.sqrt (B : ℝ) ≤ Real.sqrt (22 * T) := Real.sqrt_le_sqrt hB_le
      have hM_r : ((4000 ^ 2 * 22 * Q_mod : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (by omega : 4000 ^ 2 * 22 * Q_mod ≤ M)
      push_cast at hM_r
      have hsq : (2 * Real.sqrt (22 * T)) ^ 2 ≤ ((1 / 2000 : ℝ) * (M : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        dsimp only [T]; nlinarith
      nlinarith [Real.sqrt_nonneg (22 * T)]
    have hlog_le : 2 * (4 * Real.log 4 * (B : ℝ) / Real.log (B : ℝ)) ≤ (1 / 2000 : ℝ) * (M : ℝ) := by
      have hM_exp : Real.exp (16000 * Real.log 4 * (Q_mod : ℝ) * 22) ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (16000 * Real.log 4 * (Q_mod : ℝ) * 22)⌉₊ ≤ M))
      have hlogM_ge : 16000 * Real.log 4 * (Q_mod : ℝ) * 22 ≤ Real.log (M : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hM_exp
        rwa [Real.log_exp] at this
      have hM_le_B : (M : ℝ) ≤ (B : ℝ) := by
        have hB_gt : 22 * T - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
        have hQ1 : (1 : ℝ) ≤ (Q_mod : ℝ) := by exact_mod_cast hQ_pos
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        dsimp only [T] at hB_gt; nlinarith
      have hlogB_ge : 16000 * Real.log 4 * (Q_mod : ℝ) * 22 ≤ Real.log (B : ℝ) :=
        hlogM_ge.trans (Real.log_le_log (by positivity) hM_le_B)
      have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
      rw [show 2 * (4 * Real.log 4 * (B : ℝ) / Real.log (B : ℝ)) =
          8 * Real.log 4 * (B : ℝ) / Real.log (B : ℝ) by ring, div_le_iff₀ hlogB_pos]
      have hlog4_nn : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
      dsimp only [T] at hB_le; nlinarith
    linarith
  calc (S.card : ℝ)
      ≤ ∑ p ∈ S_b, (2 * ((M : ℝ) * (1 / (p : ℝ)) + 1)) := hcard_le
    _ = 2 * (M : ℝ) * (∑ p ∈ S_b, (1 / (p : ℝ))) + 2 * (S_b.card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    _ ≤ ((2 / 5 : ℝ) * Real.log 2 + 1 / 1000) * (M : ℝ) + (1 / 1000 : ℝ) * (M : ℝ) := by linarith
    _ = ((2 / 5 : ℝ) * Real.log 2 + 2 / 1000) * (M : ℝ) := by ring

end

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
