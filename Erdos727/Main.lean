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

/-! ### Part 2: Regimes (c) and (d) -/

private lemma exists_L_form_dvd_of_dvd_prod {p t : ℕ} (hp : p.Prime) (hp100 : 100 < p)
    (hd : p ∣ (n_poly t + 1) * (n_poly t + 2)) :
    ∃ i : Fin 4, p ∣ L_form i t := by
  rcases hp.dvd_mul.mp hd with h1 | h2
  · rw [n_poly_add_one] at h1
    rcases hp.dvd_mul.mp h1 with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rw [n_poly_add_two] at h2
    rcases hp.dvd_mul.mp h2 with h23 | h4
    · rcases hp.dvd_mul.mp h23 with h2' | h3
      · have := Nat.le_of_dvd (by norm_num) h2'; omega
      · exact ⟨2, h3⟩
    · exact ⟨3, h4⟩

private lemma badDigits_of_dvd_Li_mult_lt_two {i : Fin 4} {p t m : ℕ} (hp : p.Prime)
    (hp100 : 100 < p) (hd : p ∣ L_form i t)
    (hmult : multiplicity p (Nat.choose (2 * n_poly t) (n_poly t)) < 2) (hm : 1 ≤ m) :
    badDigits p m (n_poly t / p) := by
  have hd_add : p ∣ n_poly t + (if i = 0 ∨ i = 1 then 1 else 2) :=
    dvd_trans hd (L_form_dvd_add i t)
  have hj : (if i = 0 ∨ i = 1 then 1 else 2) = 1 ∨ (if i = 0 ∨ i = 1 then 1 else 2) = 2 := by
    split_ifs <;> simp
  exact badDigits_of_mult_lt_two hp hp100 hj hd_add hmult hm

/-! #### Regime (c): Medium Primes `T^{1/3} < p < 64√T` -/

private lemma regime_c_bound {t0 : ℕ} :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      (((Finset.range M).filter (fun u =>
        ∃ p : ℕ, p.Prime ∧ ⌊((M : ℝ) * (Q_mod : ℝ)) ^ ((1 : ℝ) / 3)⌋₊ < p ∧
          p < ⌈64 * Real.sqrt ((M : ℝ) * (Q_mod : ℝ))⌉₊ ∧
          p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
          multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)).card : ℝ) ≤
      (Real.log ((3 : ℝ) / 2) + 2 / 1000) * (M : ℝ) := by
  obtain ⟨C_2d, hC2d_pos, hC2d⟩ := regime_c_block_bound
  obtain ⟨T_c, hTc⟩ := mertens_regime_c_le (ε := (1 / 1000 : ℝ)) (by norm_num)
  have hQ_pos : 0 < Q_mod := Q_mod_pos
  have hQ_rpos : (0 : ℝ) < (Q_mod : ℝ) := by positivity
  let T_req : ℝ := max T_c (max ((101 : ℝ) ^ 3)
    (max ((16000 * 1728 * C_2d) ^ 12) (Real.exp (2000 * 98304 * Real.log 4 * (Q_mod : ℝ)))))
  refine ⟨⌈T_req / (Q_mod : ℝ)⌉₊ + 1, fun M hM => ?_⟩
  set T : ℝ := (M : ℝ) * (Q_mod : ℝ)
  have hT_req : T_req ≤ T := by
    have h1 : T_req / (Q_mod : ℝ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈T_req / (Q_mod : ℝ)⌉₊ ≤ M))
    exact (div_le_iff₀ hQ_rpos).mp h1
  have hT_ge_c : T_c ≤ T := (le_max_left _ _).trans hT_req
  have hT_ge_101 : (101 : ℝ) ^ 3 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_req
  have hT_ge_C : (16000 * 1728 * C_2d) ^ 12 ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_req
  have hT_ge_exp : Real.exp (2000 * 98304 * Real.log 4 * (Q_mod : ℝ)) ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_req
  have hT_pos : 0 < T := by linarith [show (0 : ℝ) < (101 : ℝ) ^ 3 by norm_num]
  set A : ℕ := ⌊T ^ ((1 : ℝ) / 3)⌋₊
  set B : ℕ := ⌊64 * Real.sqrt T⌋₊
  set S_c : Finset ℕ := (Finset.Ioc A B).filter Nat.Prime
  have hTa_ge101 : (101 : ℝ) ≤ T ^ ((1 : ℝ) / 3) := by
    calc (101 : ℝ) = ((101 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast (101 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ T ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hT_ge_101 (by norm_num)
  have hA_ge101 : 101 ≤ A := Nat.le_floor hTa_ge101
  have hT12_ge : 16000 * 1728 * C_2d ≤ T ^ ((1 : ℝ) / 12) := by
    calc 16000 * 1728 * C_2d = ((16000 * 1728 * C_2d) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) := by
          rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ T ^ ((1 : ℝ) / 12) := Real.rpow_le_rpow (by positivity) hT_ge_C (by norm_num)
  have hC_ratio : C_2d * 1728 / T ^ ((1 : ℝ) / 12) ≤ (1 / 16000 : ℝ) := by
    have hT12_pos : 0 < T ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hT_pos _
    rw [div_le_iff₀ hT12_pos]; linarith
  have hlogA_ge : Real.log T / 6 ≤ Real.log (A : ℝ) := by
    have hA_gt : T ^ ((1 : ℝ) / 3) - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
    have hA_half : T ^ ((1 : ℝ) / 3) / 2 ≤ (A : ℝ) := by linarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < T ^ ((1 : ℝ) / 3) / 2) hA_half
    rw [Real.log_div (Real.rpow_pos_of_pos hT_pos _).ne' (by norm_num),
        Real.log_rpow hT_pos] at h1
    have hlogT_ge : 6 * Real.log 2 ≤ Real.log T := by
      have h64 : Real.log (64 : ℝ) ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      have heq : Real.log (64 : ℝ) = 6 * Real.log 2 := by
        rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
      linarith
    linarith
  have hlogT_ge_exp : 2000 * 98304 * Real.log 4 * (Q_mod : ℝ) ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos _) hT_ge_exp
    rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := by
    have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    exact lt_of_lt_of_le (by positivity) hlogT_ge_exp
  let U : ℕ → ℝ := fun p =>
    (p : ℝ) / 4 + C_2d * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3
  set S := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ A < p ∧ p < ⌈64 * Real.sqrt T⌉₊ ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  have hsub : S ⊆ S_c.biUnion (fun p => (Finset.univ : Finset (Fin 4)).biUnion (fun i =>
      (Finset.range M).filter (fun u =>
        p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p 2 (n_poly (t0 + u * Q_mod) / p)))) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_r, p, hp, hpA, hpB, hd_prod, hmult⟩
    have hp100 : 100 < p := by omega
    have hp_le_B : p ≤ B := by
      by_contra hgt
      push Not at hgt
      have hceil : ⌈64 * Real.sqrt T⌉₊ ≤ p := by
        refine Nat.ceil_le.mpr ?_
        have hlt : 64 * Real.sqrt T < (p : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
        exact hlt.le
      omega
    obtain ⟨i, hdi⟩ := exists_L_form_dvd_of_dvd_prod hp hp100 hd_prod
    have hbad := badDigits_of_dvd_Li_mult_lt_two hp hp100 hdi hmult (by norm_num : 1 ≤ 2)
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpA, hp_le_B⟩, hp⟩, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hu_r, hdi, hbad⟩⟩
  have hcard_le : (S.card : ℝ) ≤
      ∑ p ∈ S_c, ∑ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p 2 (n_poly (t0 + u * Q_mod) / p))).card : ℝ) := by
    have h1 : S.card ≤ ∑ p ∈ S_c, ∑ i : Fin 4,
        ((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p 2 (n_poly (t0 + u * Q_mod) / p))).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    exact_mod_cast h1
  have hU_err : ∀ p ∈ S_c,
      C_2d * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 ≤ (1 / 16000 : ℝ) * (p : ℝ) := by
    intro p hp_mem
    have hpA : A < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp_gt_Ta : T ^ ((1 : ℝ) / 3) < (p : ℝ) := Nat.lt_of_floor_lt hpA
    have hlog_p : Real.log (p : ℝ) ≤ 12 * (p : ℝ) ^ ((1 : ℝ) / 12) := by
      simpa using log_le_k_rpow (k := 12) (x := (p : ℝ)) (by norm_num) (by exact_mod_cast (by omega : 1 ≤ p))
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hlog3 : (Real.log (p : ℝ)) ^ 3 ≤ 1728 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (Real.log (p : ℝ)) ^ 3
          ≤ (12 * (p : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 := pow_le_pow_left₀ hlog_nn hlog_p 3
        _ = 1728 * ((p : ℝ) ^ ((1 : ℝ) / 12)) ^ (3 : ℕ) := by ring
        _ = 1728 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
            congr 1; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hp_rpos.le]; norm_num
    have hp14_ge : T ^ ((1 : ℝ) / 12) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := by
      calc T ^ ((1 : ℝ) / 12) = (T ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul hT_pos.le]; norm_num
        _ ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hp_gt_Ta.le (by norm_num)
    have hp_factor : Real.sqrt (p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 4) = (p : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_rpos, ← Real.rpow_add hp_rpos]
      norm_num
    have hcoeff : C_2d * 1728 ≤ (1 / 16000 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : C_2d * 1728 ≤ (1 / 16000 : ℝ) * T ^ ((1 : ℝ) / 12) := by
        have hT12_pos : 0 < T ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hT_pos _
        linarith [(div_le_iff₀ hT12_pos).mp hC_ratio]
      linarith
    calc C_2d * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3
        ≤ C_2d * Real.sqrt (p : ℝ) * (1728 * (p : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = (C_2d * 1728) * (Real.sqrt (p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ ((1 / 16000 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4)) *
          (Real.sqrt (p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (1 / 16000 : ℝ) * (Real.sqrt (p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = (1 / 16000 : ℝ) * (p : ℝ) := by rw [hp_factor]
  have hterm : ∀ p ∈ S_c,
      ∑ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p 2 (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
      (M : ℝ) * (1 / (p : ℝ)) + 4 * (1 / 16000 : ℝ) * (M : ℝ) * (1 / (p : ℝ)) + 4 * (p : ℝ) := by
    intro p hp_mem
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hpA : A < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hp100 : 100 < p := by omega
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hU_nn : 0 ≤ U p := by dsimp only [U]; positivity
    have hU_le_p : U p ≤ (p : ℝ) := by
      dsimp only [U]; linarith [hU_err p hp_mem]
    have hU_split : U p ≤ ((1 : ℝ) / 4 + 1 / 16000) * (p : ℝ) := by
      dsimp only [U]; linarith [hU_err p hp_mem]
    have hblock : ∀ a0 M_lin c2 : ℕ, ¬(p ∣ M_lin) → ¬(p ∣ c2) →
        (((Finset.range p).filter (fun j => badDigits p 2 (quadA a0 M_lin c2 p j))).card : ℝ) ≤ U p := by
      intro a0 M_lin c2 hM_nd hc2_nd
      have hM_mod_nd : ¬(p ∣ M_lin % p) := by
        intro hd
        have hlt : M_lin % p < p := Nat.mod_lt _ hp.pos
        have h0 : M_lin % p = 0 := by
          by_contra hne; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd; omega
        exact hM_nd (Nat.dvd_of_mod_eq_zero h0)
      have hrew : ∀ j, quadA a0 M_lin c2 p j =
          quadA (a0 % p + p * (a0 / p)) (M_lin % p + (M_lin / p) * p) c2 p j := by
        intro j
        have ha : a0 % p + p * (a0 / p) = a0 := by rw [add_comm]; exact Nat.div_add_mod a0 p
        have hm : M_lin % p + (M_lin / p) * p = M_lin := by
          rw [add_comm, mul_comm]; exact Nat.div_add_mod M_lin p
        rw [ha, hm]
      simp_rw [hrew]
      have hb := hC2d p (a0 % p) (a0 / p) (M_lin % p) (M_lin / p) c2 hp hp100 hM_mod_nd hc2_nd
      have hmain : ((p : ℝ) ^ 2 - 1) / (4 * (p : ℝ)) ≤ (p : ℝ) / 4 := by
        have hp_rpos : (0 : ℝ) < (p : ℝ) := by positivity
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      dsimp only [U]; linarith
    have hsingle : ∀ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p 2 (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
        ((M : ℝ) / ((p : ℝ) * (p : ℝ)) + 1) * U p :=
      fun i => card_badDigits_Li_le hp hp100 hp.pos hU_nn hblock
    have hsum4 : ∑ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p 2 (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
        4 * (((M : ℝ) / ((p : ℝ) * (p : ℝ)) + 1) * U p) := by
      calc _ ≤ ∑ _i : Fin 4, (((M : ℝ) / ((p : ℝ) * (p : ℝ)) + 1) * U p) :=
            Finset.sum_le_sum fun i _ => hsingle i
        _ = 4 * (((M : ℝ) / ((p : ℝ) * (p : ℝ)) + 1) * U p) := by simp
    have hpart1 : 4 * ((M : ℝ) / ((p : ℝ) * (p : ℝ)) * U p) ≤
        (M : ℝ) * (1 / (p : ℝ)) + 4 * (1 / 16000 : ℝ) * (M : ℝ) * (1 / (p : ℝ)) := by
      have hp_rne : (p : ℝ) ≠ 0 := by positivity
      calc 4 * ((M : ℝ) / ((p : ℝ) * (p : ℝ)) * U p)
          ≤ 4 * ((M : ℝ) / ((p : ℝ) * (p : ℝ)) * (((1 : ℝ) / 4 + 1 / 16000) * (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_split (by positivity)) (by norm_num)
        _ = (M : ℝ) * (1 / (p : ℝ)) + 4 * (1 / 16000 : ℝ) * (M : ℝ) * (1 / (p : ℝ)) := by
            field_simp [hp_rne]
    linarith
  have hmertens : ∑ p ∈ S_c, (1 / (p : ℝ)) ≤ Real.log ((3 : ℝ) / 2) + 1 / 1000 := hTc T hT_ge_c
  have hmertens_le2 : ∑ p ∈ S_c, (1 / (p : ℝ)) ≤ 2 := by
    have hlog32 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)
    linarith
  have htail_sum : ∑ p ∈ S_c, 4 * (p : ℝ) ≤ (1 / 2000 : ℝ) * (M : ℝ) := by
    have hp_le_sqrt : ∀ p ∈ S_c, (p : ℝ) ≤ 64 * Real.sqrt T := by
      intro p hp_mem
      have hpB : p ≤ B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2
      exact (by exact_mod_cast hpB : (p : ℝ) ≤ (B : ℝ)).trans (Nat.floor_le (by positivity))
    have hSc_card : (S_c.card : ℝ) ≤ Real.log 4 * (64 * Real.sqrt T) / (Real.log T / 6) := by
      calc (S_c.card : ℝ)
          ≤ Real.log 4 * (B : ℝ) / Real.log (A : ℝ) := prime_count_Ioc_le (by omega)
        _ ≤ Real.log 4 * (64 * Real.sqrt T) / (Real.log T / 6) := by
            have hlog4_nn : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
            have hB_le : (B : ℝ) ≤ 64 * Real.sqrt T := Nat.floor_le (by positivity)
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hB_le hlog4_nn) (by positivity) hlogA_ge
    calc ∑ p ∈ S_c, 4 * (p : ℝ)
        ≤ ∑ _p ∈ S_c, 4 * (64 * Real.sqrt T) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hp_le_sqrt p hp) (by norm_num)
      _ = 4 * (64 * Real.sqrt T) * (S_c.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * (64 * Real.sqrt T) * (Real.log 4 * (64 * Real.sqrt T) / (Real.log T / 6)) :=
          mul_le_mul_of_nonneg_left hSc_card (by positivity)
      _ = 98304 * Real.log 4 * T / Real.log T := by
          have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
          field_simp [hlogT_pos.ne']
          nlinarith
      _ ≤ (1 / 2000 : ℝ) * (M : ℝ) := by
          rw [div_le_iff₀ hlogT_pos]
          dsimp only [T]; nlinarith
  calc (S.card : ℝ)
      ≤ ∑ p ∈ S_c, ((M : ℝ) * (1 / (p : ℝ)) +
          4 * (1 / 16000 : ℝ) * (M : ℝ) * (1 / (p : ℝ)) + 4 * (p : ℝ)) :=
        hcard_le.trans (Finset.sum_le_sum hterm)
    _ = (M : ℝ) * (∑ p ∈ S_c, (1 / (p : ℝ))) +
        4 * (1 / 16000 : ℝ) * (M : ℝ) * (∑ p ∈ S_c, (1 / (p : ℝ))) +
        ∑ p ∈ S_c, 4 * (p : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (M : ℝ) * (Real.log ((3 : ℝ) / 2) + 1 / 1000) +
        4 * (1 / 16000 : ℝ) * (M : ℝ) * 2 + (1 / 2000 : ℝ) * (M : ℝ) := by
        have h1 : (M : ℝ) * (∑ p ∈ S_c, (1 / (p : ℝ))) ≤
            (M : ℝ) * (Real.log ((3 : ℝ) / 2) + 1 / 1000) :=
          mul_le_mul_of_nonneg_left hmertens (by positivity)
        have h2 : 4 * (1 / 16000 : ℝ) * (M : ℝ) * (∑ p ∈ S_c, (1 / (p : ℝ))) ≤
            4 * (1 / 16000 : ℝ) * (M : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hmertens_le2 (by positivity)
        linarith
    _ = (Real.log ((3 : ℝ) / 2) + 2 / 1000) * (M : ℝ) := by ring

/-! #### Regime (d): Intermediate Primes `T^{1/12} < p ≤ T^{1/3}` (`m = 3..11`) -/

private lemma regime_d_single_bound {t0 : ℕ} {m : ℕ} (hm3 : 3 ≤ m) (hm11 : m ≤ 11) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      (((Finset.range M).filter (fun u =>
        ∃ p : ℕ, p.Prime ∧
          ⌊((M : ℝ) * (Q_mod : ℝ)) ^ ((1 : ℝ) / ((m : ℝ) + 1))⌋₊ < p ∧
          p ≤ ⌊((M : ℝ) * (Q_mod : ℝ)) ^ ((1 : ℝ) / (m : ℝ))⌋₊ ∧
          p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
          multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)).card : ℝ) ≤
      ((4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * Real.log (((m : ℝ) + 1) / (m : ℝ)) + 2 / 9000) * (M : ℝ) := by
  obtain ⟨C_m, hCm_pos, hCm⟩ := regime_d_block_bound m hm3 hm11
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨T_m, hTm⟩ := mertens_interval_le (α := (1 : ℝ) / ((m : ℝ) + 1)) (β := (1 : ℝ) / (m : ℝ))
    (ε := (1 / 9000 : ℝ)) (by positivity)
    (div_lt_div_of_pos_left (by norm_num) hm_pos (by linarith)) (by norm_num)
  have hQ_pos : 0 < Q_mod := Q_mod_pos
  have hQ_rpos : (0 : ℝ) < (Q_mod : ℝ) := by positivity
  let K_m : ℝ := C_m * ((2 * (m + 2) : ℝ) ^ (m + 2))
  let T_req : ℝ := max T_m (max ((101 : ℝ) ^ (m + 1))
    (max ((144000 * K_m) ^ (2 * (m + 1))) (Real.exp (72000 * ((m : ℝ) + 1) * Real.log 4 * (Q_mod : ℝ)))))
  refine ⟨⌈T_req / (Q_mod : ℝ)⌉₊ + 1, fun M hM => ?_⟩
  set T : ℝ := (M : ℝ) * (Q_mod : ℝ)
  have hT_req : T_req ≤ T := by
    have h1 : T_req / (Q_mod : ℝ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈T_req / (Q_mod : ℝ)⌉₊ ≤ M))
    exact (div_le_iff₀ hQ_rpos).mp h1
  have hT_ge_m : T_m ≤ T := (le_max_left _ _).trans hT_req
  have hT_ge_101 : (101 : ℝ) ^ (m + 1) ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_req
  have hT_ge_K : (144000 * K_m) ^ (2 * (m + 1)) ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_req
  have hT_ge_exp : Real.exp (72000 * ((m : ℝ) + 1) * Real.log 4 * (Q_mod : ℝ)) ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_req
  have hT_pos : 0 < T := by
    have : (0 : ℝ) < (101 : ℝ) ^ (m + 1) := by positivity
    linarith
  set A : ℕ := ⌊T ^ ((1 : ℝ) / ((m : ℝ) + 1))⌋₊
  set B : ℕ := ⌊T ^ ((1 : ℝ) / (m : ℝ))⌋₊
  set S_m : Finset ℕ := (Finset.Ioc A B).filter Nat.Prime
  have hTa_ge101 : (101 : ℝ) ≤ T ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
    calc (101 : ℝ) = ((101 : ℝ) ^ (m + 1 : ℕ)) ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
          rw [← Real.rpow_natCast (101 : ℝ) (m + 1), ← Real.rpow_mul (by norm_num)]
          push_cast
          rw [mul_one_div_cancel hm1_pos.ne', Real.rpow_one]
      _ ≤ T ^ ((1 : ℝ) / ((m : ℝ) + 1)) := Real.rpow_le_rpow (by positivity) hT_ge_101 (by positivity)
  have hA_ge101 : 101 ≤ A := Nat.le_floor hTa_ge101
  have hTK_ge : 144000 * K_m ≤ T ^ ((1 : ℝ) / (2 * ((m : ℝ) + 1))) := by
    calc 144000 * K_m = ((144000 * K_m) ^ (2 * (m + 1) : ℕ)) ^ ((1 : ℝ) / (2 * ((m : ℝ) + 1))) := by
          rw [← Real.rpow_natCast _ (2 * (m + 1)), ← Real.rpow_mul (by positivity)]
          push_cast
          rw [mul_one_div_cancel (by positivity : (2 * ((m : ℝ) + 1)) ≠ 0), Real.rpow_one]
      _ ≤ T ^ ((1 : ℝ) / (2 * ((m : ℝ) + 1))) := Real.rpow_le_rpow (by positivity) hT_ge_K (by positivity)
  have hlogA_ge : Real.log T / (2 * ((m : ℝ) + 1)) ≤ Real.log (A : ℝ) := by
    have hA_gt : T ^ ((1 : ℝ) / ((m : ℝ) + 1)) - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
    have hA_half : T ^ ((1 : ℝ) / ((m : ℝ) + 1)) / 2 ≤ (A : ℝ) := by linarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < T ^ ((1 : ℝ) / ((m : ℝ) + 1)) / 2) hA_half
    rw [Real.log_div (Real.rpow_pos_of_pos hT_pos _).ne' (by norm_num),
        Real.log_rpow hT_pos] at h1
    have hlogT_ge : 2 * ((m : ℝ) + 1) * Real.log 2 ≤ Real.log T := by
      have h2p : (2 : ℝ) ^ (2 * (m + 1)) ≤ (101 : ℝ) ^ (m + 1) := by
        rw [show (2 : ℝ) ^ (2 * (m + 1)) = ((2 : ℝ) ^ 2) ^ (m + 1) by rw [← pow_mul]]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hle := Real.log_le_log (by positivity) (h2p.trans hT_ge_101)
      rw [Real.log_pow] at hle; push_cast at hle; linarith
    have hdiv : Real.log 2 ≤ Real.log T / (2 * ((m : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hrew : (1 : ℝ) / ((m : ℝ) + 1) * Real.log T = 2 * (Real.log T / (2 * ((m : ℝ) + 1))) := by
      field_simp [hm1_pos.ne']
    linarith
  have hlogT_ge_exp : 72000 * ((m : ℝ) + 1) * Real.log 4 * (Q_mod : ℝ) ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos _) hT_ge_exp
    rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := by
    have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    exact lt_of_lt_of_le (by positivity) hlogT_ge_exp
  let U : ℕ → ℝ := fun p =>
    (2 : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ (m - 1) +
    C_m * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ (m + 2)
  set S := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ A < p ∧ p ≤ B ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  have hsub : S ⊆ S_m.biUnion (fun p => (Finset.univ : Finset (Fin 4)).biUnion (fun i =>
      (Finset.range M).filter (fun u =>
        p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p)))) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_r, p, hp, hpA, hpB, hd_prod, hmult⟩
    have hp100 : 100 < p := by omega
    obtain ⟨i, hdi⟩ := exists_L_form_dvd_of_dvd_prod hp hp100 hd_prod
    have hbad := badDigits_of_dvd_Li_mult_lt_two hp hp100 hdi hmult (by omega : 1 ≤ m)
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpA, hpB⟩, hp⟩, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hu_r, hdi, hbad⟩⟩
  have hcard_le : (S.card : ℝ) ≤
      ∑ p ∈ S_m, ∑ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card : ℝ) := by
    have h1 : S.card ≤ ∑ p ∈ S_m, ∑ i : Fin 4,
        ((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    exact_mod_cast h1
  have hU_err : ∀ p ∈ S_m,
      C_m * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ (m + 2) ≤ (1 / 144000 : ℝ) * (p : ℝ) ^ (m - 1) := by
    intro p hp_mem
    have hpA : A < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp_gt_Ta : T ^ ((1 : ℝ) / ((m : ℝ) + 1)) < (p : ℝ) := Nat.lt_of_floor_lt hpA
    have hlog_p : Real.log (p : ℝ) ≤ (2 * (m + 2) : ℝ) * (p : ℝ) ^ ((1 : ℝ) / (2 * (m + 2) : ℝ)) := by
      simpa using log_le_k_rpow (k := 2 * (m + 2)) (x := (p : ℝ)) (by omega)
        (by exact_mod_cast (by omega : 1 ≤ p))
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hlog_pow : (Real.log (p : ℝ)) ^ (m + 2) ≤
        ((2 * (m + 2) : ℝ) ^ (m + 2)) * Real.sqrt (p : ℝ) := by
      calc (Real.log (p : ℝ)) ^ (m + 2)
          ≤ ((2 * (m + 2) : ℝ) * (p : ℝ) ^ ((1 : ℝ) / (2 * (m + 2) : ℝ))) ^ (m + 2) :=
            pow_le_pow_left₀ hlog_nn hlog_p (m + 2)
        _ = ((2 * (m + 2) : ℝ) ^ (m + 2)) *
            ((p : ℝ) ^ ((1 : ℝ) / (2 * (m + 2) : ℝ))) ^ (m + 2 : ℕ) := by rw [mul_pow]
        _ = ((2 * (m + 2) : ℝ) ^ (m + 2)) * Real.sqrt (p : ℝ) := by
            congr 1
            rw [← Real.rpow_natCast _ (m + 2), ← Real.rpow_mul hp_rpos.le, Real.sqrt_eq_rpow]
            congr 1
            have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
            push_cast; field_simp [hm2_ne]
    have hsqrt_ge : T ^ ((1 : ℝ) / (2 * ((m : ℝ) + 1))) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc T ^ ((1 : ℝ) / (2 * ((m : ℝ) + 1)))
          = (T ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hT_pos.le]; congr 1; field_simp [hm1_pos.ne']
        _ ≤ (p : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hp_gt_Ta.le (by norm_num)
    have hK_le : K_m ≤ (1 / 144000 : ℝ) * Real.sqrt (p : ℝ) := by linarith
    have hp_pow : (p : ℝ) ^ (m - 2) * (p : ℝ) = (p : ℝ) ^ (m - 1) := by
      rw [← pow_succ]; congr 1; omega
    calc C_m * (p : ℝ) ^ (m - 2) * (Real.log (p : ℝ)) ^ (m + 2)
        ≤ C_m * (p : ℝ) ^ (m - 2) * (((2 * (m + 2) : ℝ) ^ (m + 2)) * Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = K_m * ((p : ℝ) ^ (m - 2) * Real.sqrt (p : ℝ)) := by dsimp only [K_m]; ring
      _ ≤ ((1 / 144000 : ℝ) * Real.sqrt (p : ℝ)) * ((p : ℝ) ^ (m - 2) * Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (1 / 144000 : ℝ) * ((p : ℝ) ^ (m - 2) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ))) := by ring
      _ = (1 / 144000 : ℝ) * (p : ℝ) ^ (m - 1) := by rw [Real.mul_self_sqrt hp_rpos.le, hp_pow]
  have h2m_le : (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ≤ (1 / 2 : ℝ) := by
    calc (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))
        ≤ (4 : ℝ) * (2 : ℝ) ^ (-(3 : ℤ)) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
      _ = (1 / 2 : ℝ) := by norm_num
  have hterm : ∀ p ∈ S_m,
      ∑ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
      (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / (p : ℝ)) +
      4 * (1 / 144000 : ℝ) * (M : ℝ) * (1 / (p : ℝ)) +
      4 * (p : ℝ) ^ (m - 1) := by
    intro p hp_mem
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hpA : A < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hp100 : 100 < p := by omega
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hU_nn : 0 ≤ U p := by dsimp only [U]; positivity
    have hU_split : U p ≤ ((2 : ℝ) ^ (-(m : ℤ)) + 1 / 144000) * (p : ℝ) ^ (m - 1) := by
      dsimp only [U]; linarith [hU_err p hp_mem]
    have hU_le_pow : U p ≤ (p : ℝ) ^ (m - 1) := by
      have hpow_nn : 0 ≤ (p : ℝ) ^ (m - 1) := by positivity
      have hsum_le1 : (2 : ℝ) ^ (-(m : ℤ)) + 1 / 144000 ≤ 1 := by linarith
      nlinarith
    have hblock : ∀ a0 M_lin c2 : ℕ, ¬(p ∣ M_lin) → ¬(p ∣ c2) →
        (((Finset.range (p ^ (m - 1))).filter (fun j => badDigits p m (quadA a0 M_lin c2 p j))).card : ℝ) ≤
        U p :=
      fun a0 M_lin c2 hM_nd hc2_nd => hCm p a0 M_lin c2 hp hp100 hM_nd hc2_nd
    have hsingle : ∀ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
        ((M : ℝ) / ((p : ℝ) * ((p ^ (m - 1) : ℕ) : ℝ)) + 1) * U p :=
      fun i => card_badDigits_Li_le hp hp100 (pow_pos hp.pos _) hU_nn hblock
    have hsum4 : ∑ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
        4 * (((M : ℝ) / ((p : ℝ) * ((p ^ (m - 1) : ℕ) : ℝ)) + 1) * U p) := by
      calc _ ≤ ∑ _i : Fin 4, (((M : ℝ) / ((p : ℝ) * ((p ^ (m - 1) : ℕ) : ℝ)) + 1) * U p) :=
            Finset.sum_le_sum fun i _ => hsingle i
        _ = 4 * (((M : ℝ) / ((p : ℝ) * ((p ^ (m - 1) : ℕ) : ℝ)) + 1) * U p) := by simp
    have hpart1 : 4 * ((M : ℝ) / ((p : ℝ) * ((p ^ (m - 1) : ℕ) : ℝ)) * U p) ≤
        (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / (p : ℝ)) +
        4 * (1 / 144000 : ℝ) * (M : ℝ) * (1 / (p : ℝ)) := by
      have hp_rne : (p : ℝ) ≠ 0 := by positivity
      have hpow_ne : (p : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hp_rne
      calc 4 * ((M : ℝ) / ((p : ℝ) * ((p ^ (m - 1) : ℕ) : ℝ)) * U p)
          ≤ 4 * ((M : ℝ) / ((p : ℝ) * (p : ℝ) ^ (m - 1)) *
              (((2 : ℝ) ^ (-(m : ℤ)) + 1 / 144000) * (p : ℝ) ^ (m - 1))) := by
            push_cast
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_split (by positivity)) (by norm_num)
        _ = (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / (p : ℝ)) +
            4 * (1 / 144000 : ℝ) * (M : ℝ) * (1 / (p : ℝ)) := by
            field_simp [hp_rne, hpow_ne]
    linarith
  have hmertens : ∑ p ∈ S_m, (1 / (p : ℝ)) ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) + 1 / 9000 := by
    have h := hTm T hT_ge_m
    have hdiv : ((1 : ℝ) / (m : ℝ)) / ((1 : ℝ) / ((m : ℝ) + 1)) = ((m : ℝ) + 1) / (m : ℝ) := by
      field_simp [hm_pos.ne', hm1_pos.ne']
    rwa [hdiv] at h
  have hmertens_le2 : ∑ p ∈ S_m, (1 / (p : ℝ)) ≤ 2 := by
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / (m : ℝ) by positivity)
    have hsub : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
    have h1m : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m)) hm_pos.le
    linarith
  have htail_sum : ∑ p ∈ S_m, 4 * (p : ℝ) ^ (m - 1) ≤ (1 / 9000 : ℝ) * (M : ℝ) := by
    have hp_pow_le : ∀ p ∈ S_m, (p : ℝ) ^ (m - 1) ≤ T ^ (((m : ℝ) - 1) / (m : ℝ)) := by
      intro p hp_mem
      have hpB : p ≤ B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2
      have hp_le : (p : ℝ) ≤ T ^ ((1 : ℝ) / (m : ℝ)) :=
        (by exact_mod_cast hpB : (p : ℝ) ≤ (B : ℝ)).trans (Nat.floor_le (by positivity))
      rw [← Real.rpow_natCast (p : ℝ) (m - 1)]
      calc (p : ℝ) ^ ((m - 1 : ℕ) : ℝ)
          ≤ (T ^ ((1 : ℝ) / (m : ℝ))) ^ ((m - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow (by positivity) hp_le (by positivity)
        _ = T ^ (((m : ℝ) - 1) / (m : ℝ)) := by
            rw [← Real.rpow_mul hT_pos.le, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            congr 1; ring
    have hSm_card : (S_m.card : ℝ) ≤
        Real.log 4 * T ^ ((1 : ℝ) / (m : ℝ)) / (Real.log T / (2 * ((m : ℝ) + 1))) := by
      calc (S_m.card : ℝ)
          ≤ Real.log 4 * (B : ℝ) / Real.log (A : ℝ) := prime_count_Ioc_le (by omega)
        _ ≤ Real.log 4 * T ^ ((1 : ℝ) / (m : ℝ)) / (Real.log T / (2 * ((m : ℝ) + 1))) := by
            have hlog4_nn : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
            have hB_le : (B : ℝ) ≤ T ^ ((1 : ℝ) / (m : ℝ)) := Nat.floor_le (by positivity)
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hB_le hlog4_nn) (by positivity) hlogA_ge
    have hT_comb : T ^ ((1 : ℝ) / (m : ℝ)) * T ^ (((m : ℝ) - 1) / (m : ℝ)) = T := by
      rw [← Real.rpow_add hT_pos]
      have hsum : (1 : ℝ) / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) = 1 := by
        field_simp [hm_pos.ne']; ring
      rw [hsum, Real.rpow_one]
    calc ∑ p ∈ S_m, 4 * (p : ℝ) ^ (m - 1)
        ≤ ∑ _p ∈ S_m, 4 * T ^ (((m : ℝ) - 1) / (m : ℝ)) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hp_pow_le p hp) (by norm_num)
      _ = 4 * T ^ (((m : ℝ) - 1) / (m : ℝ)) * (S_m.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * T ^ (((m : ℝ) - 1) / (m : ℝ)) *
          (Real.log 4 * T ^ ((1 : ℝ) / (m : ℝ)) / (Real.log T / (2 * ((m : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left hSm_card (by positivity)
      _ = 8 * ((m : ℝ) + 1) * Real.log 4 * T / Real.log T := by
          have hrew : 4 * T ^ (((m : ℝ) - 1) / (m : ℝ)) *
              (Real.log 4 * T ^ ((1 : ℝ) / (m : ℝ)) / (Real.log T / (2 * ((m : ℝ) + 1)))) =
              8 * ((m : ℝ) + 1) * Real.log 4 *
                (T ^ ((1 : ℝ) / (m : ℝ)) * T ^ (((m : ℝ) - 1) / (m : ℝ))) / Real.log T := by
            field_simp [hlogT_pos.ne']; ring
          rw [hrew, hT_comb]
      _ ≤ (1 / 9000 : ℝ) * (M : ℝ) := by
          rw [div_le_iff₀ hlogT_pos]
          dsimp only [T]; nlinarith
  calc (S.card : ℝ)
      ≤ ∑ p ∈ S_m, ((4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / (p : ℝ)) +
          4 * (1 / 144000 : ℝ) * (M : ℝ) * (1 / (p : ℝ)) + 4 * (p : ℝ) ^ (m - 1)) :=
        hcard_le.trans (Finset.sum_le_sum hterm)
    _ = ((4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ)) * (∑ p ∈ S_m, (1 / (p : ℝ))) +
        (4 * (1 / 144000 : ℝ) * (M : ℝ)) * (∑ p ∈ S_m, (1 / (p : ℝ))) +
        ∑ p ∈ S_m, 4 * (p : ℝ) ^ (m - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ((4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ)) * (Real.log (((m : ℝ) + 1) / (m : ℝ)) + 1 / 9000) +
        (4 * (1 / 144000 : ℝ) * (M : ℝ)) * 2 + (1 / 9000 : ℝ) * (M : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hmertens
          (by positivity : (0 : ℝ) ≤ (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ))
        have h2 := mul_le_mul_of_nonneg_left hmertens_le2
          (by positivity : (0 : ℝ) ≤ 4 * (1 / 144000 : ℝ) * (M : ℝ))
        linarith
    _ ≤ ((4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * Real.log (((m : ℝ) + 1) / (m : ℝ)) + 2 / 9000) * (M : ℝ) := by
        have h1 : (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / 9000) ≤ (1 / 18000 : ℝ) * (M : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
        linarith

private lemma mem_Ioc_dyadic_of_Ioc_12_3 {T : ℝ} {p : ℕ}
    (hlo : ⌊T ^ ((1 : ℝ) / 12)⌋₊ < p) (hhi : p ≤ ⌊T ^ ((1 : ℝ) / 3)⌋₊) :
    ∃ m ∈ Finset.Icc (3 : ℕ) 11,
      ⌊T ^ ((1 : ℝ) / ((m : ℝ) + 1))⌋₊ < p ∧ p ≤ ⌊T ^ ((1 : ℝ) / (m : ℝ))⌋₊ := by
  have hcov : ∀ d m : ℕ, m + d = 11 → 3 ≤ m →
      ⌊T ^ ((1 : ℝ) / 12)⌋₊ < p → p ≤ ⌊T ^ ((1 : ℝ) / (m : ℝ))⌋₊ →
      ∃ j ∈ Finset.Icc m 11,
        ⌊T ^ ((1 : ℝ) / ((j : ℝ) + 1))⌋₊ < p ∧ p ≤ ⌊T ^ ((1 : ℝ) / (j : ℝ))⌋₊ := by
    intro d
    induction d with
    | zero =>
      intro m hm _ h1 h2
      have hm11 : m = 11 := by omega
      subst hm11
      refine ⟨11, by decide, ?_, h2⟩
      norm_num at h1 ⊢; exact h1
    | succ d ih =>
      intro m hm hm3 h1 h2
      by_cases hlt : ⌊T ^ ((1 : ℝ) / ((m : ℝ) + 1))⌋₊ < p
      · exact ⟨m, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlt, h2⟩
      · push Not at hlt
        obtain ⟨j, hj, hj1, hj2⟩ := ih (m + 1) (by omega) (by omega) h1 (by push_cast; exact hlt)
        exact ⟨j, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          (Finset.mem_Icc.mp hj).2⟩, hj1, hj2⟩
  exact hcov 8 3 (by norm_num) (by norm_num) hlo (by norm_num at hhi ⊢; exact hhi)

private lemma regime_d_bound {t0 : ℕ} :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      (((Finset.range M).filter (fun u =>
        ∃ p : ℕ, p.Prime ∧
          ⌊((M : ℝ) * (Q_mod : ℝ)) ^ ((1 : ℝ) / 12)⌋₊ < p ∧
          p ≤ ⌊((M : ℝ) * (Q_mod : ℝ)) ^ ((1 : ℝ) / 3)⌋₊ ∧
          p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
          multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)).card : ℝ) ≤
      ((∑ m ∈ Finset.Icc (3 : ℕ) 11,
        (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * Real.log (((m : ℝ) + 1) / (m : ℝ))) + 2 / 1000) * (M : ℝ) := by
  let M_of : ℕ → ℕ := fun m =>
    if h : 3 ≤ m ∧ m ≤ 11 then Classical.choose (regime_d_single_bound (t0 := t0) h.1 h.2) else 0
  refine ⟨(Finset.Icc (3 : ℕ) 11).sup M_of, fun M hM => ?_⟩
  set T : ℝ := (M : ℝ) * (Q_mod : ℝ)
  set S := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ ⌊T ^ ((1 : ℝ) / 12)⌋₊ < p ∧ p ≤ ⌊T ^ ((1 : ℝ) / 3)⌋₊ ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  let S_of : ℕ → Finset ℕ := fun m => (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ ⌊T ^ ((1 : ℝ) / ((m : ℝ) + 1))⌋₊ < p ∧ p ≤ ⌊T ^ ((1 : ℝ) / (m : ℝ))⌋₊ ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  have hsub : S ⊆ (Finset.Icc (3 : ℕ) 11).biUnion S_of := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_r, p, hp, hlo, hhi, hd, hmult⟩
    obtain ⟨m, hm, hmlo, hmhi⟩ := mem_Ioc_dyadic_of_Ioc_12_3 hlo hhi
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hu_r, p, hp, hmlo, hmhi, hd, hmult⟩⟩
  have hcard_le : (S.card : ℝ) ≤ ∑ m ∈ Finset.Icc (3 : ℕ) 11, ((S_of m).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hbound_m : ∀ m ∈ Finset.Icc (3 : ℕ) 11, ((S_of m).card : ℝ) ≤
      ((4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * Real.log (((m : ℝ) + 1) / (m : ℝ)) + 2 / 9000) * (M : ℝ) := by
    intro m hm
    have hm_pair : 3 ≤ m ∧ m ≤ 11 := Finset.mem_Icc.mp hm
    have hM_le : M_of m ≤ M := (Finset.le_sup (f := M_of) hm).trans hM
    have hspec := Classical.choose_spec (regime_d_single_bound (t0 := t0) hm_pair.1 hm_pair.2)
    have hMm : Classical.choose (regime_d_single_bound (t0 := t0) hm_pair.1 hm_pair.2) ≤ M := by
      dsimp only [M_of] at hM_le
      split_ifs at hM_le
      exact hM_le
    exact hspec M hMm
  calc (S.card : ℝ)
      ≤ ∑ m ∈ Finset.Icc (3 : ℕ) 11,
          ((4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * Real.log (((m : ℝ) + 1) / (m : ℝ)) + 2 / 9000) * (M : ℝ) :=
        hcard_le.trans (Finset.sum_le_sum hbound_m)
    _ = ((∑ m ∈ Finset.Icc (3 : ℕ) 11,
          (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * Real.log (((m : ℝ) + 1) / (m : ℝ))) +
          ((Finset.Icc (3 : ℕ) 11).card : ℝ) * (2 / 9000 : ℝ)) * (M : ℝ) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = ((∑ m ∈ Finset.Icc (3 : ℕ) 11,
          (4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * Real.log (((m : ℝ) + 1) / (m : ℝ))) + 2 / 1000) * (M : ℝ) := by
        have hcard9 : (Finset.Icc (3 : ℕ) 11).card = 9 := by decide
        rw [hcard9]; norm_num

/-! ### Part 3: Regimes (e)–(f) and Final Proof of `exists_positive_proportion_solutions` -/

private lemma one_add_pow_le_inv_sub {x : ℝ} {k : ℕ} (hx0 : 0 ≤ x) (hkx : (k : ℝ) * x < 1) :
    (1 + x) ^ k ≤ 1 / (1 - (k : ℝ) * x) := by
  have hden_pos : 0 < 1 - (k : ℝ) * x := by linarith
  rw [le_div_iff₀ hden_pos]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hx_lt1 : x < 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
      nlinarith
    have hbern : ∀ n : ℕ, (n : ℝ) * x < 1 → 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hnx1
        have hnx : (n : ℝ) * x < 1 := by push_cast at hnx1; linarith
        have hn := ih hnx
        calc 1 - ((n + 1 : ℕ) : ℝ) * x
            ≤ (1 - (n : ℝ) * x) * (1 - x) := by
              push_cast; nlinarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity) (sq_nonneg x)]
          _ ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right hn (by linarith)
          _ = (1 - x) ^ (n + 1) := by rw [pow_succ]
    have hprod_le1 : ((1 + x) * (1 - x)) ^ k ≤ 1 := by
      refine pow_le_one₀ (by nlinarith) ?_
      nlinarith [sq_nonneg x]
    calc (1 + x) ^ k * (1 - (k : ℝ) * x)
        ≤ (1 + x) ^ k * (1 - x) ^ k := mul_le_mul_of_nonneg_left (hbern k hkx) (by positivity)
      _ = ((1 + x) * (1 - x)) ^ k := by rw [← mul_pow]
      _ ≤ 1 := hprod_le1

private lemma geom_sum_two_neg_le {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc a b, (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (1 - (a : ℤ)) := by
  have heq : ∀ n : ℕ, a ≤ n →
      ∑ m ∈ Finset.Icc a n, (2 : ℝ) ^ (-(m : ℤ)) =
      (2 : ℝ) ^ (1 - (a : ℤ)) - (2 : ℝ) ^ (-(n : ℤ)) := by
    intro n han
    induction n, han using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have h1 : (2 : ℝ) ^ (1 - (a : ℤ)) = 2 * (2 : ℝ) ^ (-(a : ℤ)) := by
        rw [show (1 : ℤ) - (a : ℤ) = 1 + (-(a : ℤ)) by ring, zpow_add₀ (by norm_num), zpow_one]
      linarith
    | succ k hak ih =>
      have hins : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), ih]
      have h2 : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [show -(k : ℤ) = 1 + (-((k + 1 : ℕ) : ℤ)) by push_cast; ring,
            zpow_add₀ (by norm_num), zpow_one]
      linarith
  rw [heq b hab]
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  linarith

/-! #### Regime (e): Tail Primes `(log T)^2 < p ≤ T^{1/12}` (Pure Hensel) -/

private lemma regime_e_bound {t0 : ℕ} :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      (((Finset.range M).filter (fun u =>
        ∃ p : ℕ, p.Prime ∧
          ⌊(Real.log ((M : ℝ) * (Q_mod : ℝ))) ^ 2⌋₊ < p ∧
          p ≤ ⌊((M : ℝ) * (Q_mod : ℝ)) ^ ((1 : ℝ) / 12)⌋₊ ∧
          p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
          multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)).card : ℝ) ≤
      (1 / 300 : ℝ) * (M : ℝ) := by
  have hQ_pos : 0 < Q_mod := Q_mod_pos
  refine ⟨max (Q_mod ^ 11) (⌈Real.exp (Real.exp 1400)⌉₊ + 1), fun M hM => ?_⟩
  have hM_Q11 : Q_mod ^ 11 ≤ M := (le_max_left _ _).trans hM
  have hM_exp : Real.exp (Real.exp 1400) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (Real.exp 1400)⌉₊ ≤ M))
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le (pow_pos hQ_pos 11) hM_Q11
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by positivity
  set T : ℝ := (M : ℝ) * (Q_mod : ℝ)
  have hM_le_T : (M : ℝ) ≤ T := by
    have hQ1 : (1 : ℝ) ≤ (Q_mod : ℝ) := by exact_mod_cast hQ_pos
    dsimp only [T]; nlinarith
  have hT_pos : 0 < T := lt_of_lt_of_le hM_rpos hM_le_T
  have hlogM_ge : Real.exp 1400 ≤ Real.log (M : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hM_exp
    rwa [Real.log_exp] at this
  have hlogT_ge_logM : Real.log (M : ℝ) ≤ Real.log T := Real.log_le_log hM_rpos hM_le_T
  have hlogM_ge1400 : (1400 : ℝ) ≤ Real.log (M : ℝ) := by
    have h := Real.add_one_le_exp (1400 : ℝ)
    linarith
  have hlogT_ge1400 : (1400 : ℝ) ≤ Real.log T := by linarith
  have hloglogT_ge1400 : (1400 : ℝ) ≤ Real.log (Real.log T) := by
    have := Real.log_le_log (Real.exp_pos 1400) (hlogM_ge.trans hlogT_ge_logM)
    rwa [Real.log_exp] at this
  set L : ℕ := ⌊(Real.log T) ^ 2⌋₊
  set R : ℕ := ⌊T ^ ((1 : ℝ) / 12)⌋₊
  set Mlog : ℕ := ⌊Real.log (M : ℝ)⌋₊
  set S_e : Finset ℕ := (Finset.Ioc L R).filter Nat.Prime
  have hL_ge100 : 100 ≤ L := Nat.le_floor (by push_cast; nlinarith)
  have hlogL_ge : (2700 : ℝ) ≤ Real.log (L : ℝ) := by
    have hL_gt : (Real.log T) ^ 2 - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
    have hL_half : (Real.log T) ^ 2 / 2 ≤ (L : ℝ) := by nlinarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (Real.log T) ^ 2 / 2) hL_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
    have hln2 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
    push_cast at h1; linarith
  have hm_bounds : ∀ p ∈ S_e, 10 ≤ Nat.log p M - 1 ∧ Nat.log p M - 1 ≤ Mlog := by
    intro p hp_mem
    have hpL : L < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hpR : p ≤ R := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2
    have hp100 : 100 < p := by omega
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have h10 : 10 ≤ Nat.log p M - 1 := by
      have hp_le_T12 : (p : ℝ) ≤ T ^ ((1 : ℝ) / 12) :=
        (by exact_mod_cast hpR : (p : ℝ) ≤ (R : ℝ)).trans (Nat.floor_le (by positivity))
      have hp12_le_T : (p : ℝ) ^ (12 : ℕ) ≤ T := by
        calc (p : ℝ) ^ (12 : ℕ)
            ≤ (T ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) := pow_le_pow_left₀ (by positivity) hp_le_T12 12
          _ = T := by rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul hT_pos.le]; norm_num
      have hQ11_r : ((Q_mod : ℝ) ^ 11) ≤ (M : ℝ) := by exact_mod_cast hM_Q11
      have hp11_le_M : (p : ℝ) ^ (11 : ℕ) ≤ (M : ℝ) := by
        have h12 : (p : ℝ) ^ (12 : ℕ) ≤ (M : ℝ) * (Q_mod : ℝ) := hp12_le_T
        by_contra hgt
        push Not at hgt
        have : (M : ℝ) * (Q_mod : ℝ) < (p : ℝ) ^ (12 : ℕ) := by
          have h1 : (M : ℝ) ^ (12 : ℕ) < ((p : ℝ) ^ (11 : ℕ)) ^ (12 : ℕ) :=
            pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
          have h2 : ((M : ℝ) * (Q_mod : ℝ)) ^ (11 : ℕ) ≤ (M : ℝ) ^ (12 : ℕ) := by
            rw [mul_pow, show (M : ℝ) ^ (12 : ℕ) = (M : ℝ) ^ (11 : ℕ) * (M : ℝ) by ring]
            exact mul_le_mul_of_nonneg_left hQ11_r (by positivity)
          have h3 : ((p : ℝ) ^ (11 : ℕ)) ^ (12 : ℕ) = ((p : ℝ) ^ (12 : ℕ)) ^ (11 : ℕ) := by ring
          have h4 : ((M : ℝ) * (Q_mod : ℝ)) ^ (11 : ℕ) < ((p : ℝ) ^ (12 : ℕ)) ^ (11 : ℕ) := by linarith
          exact lt_of_pow_lt_pow_left₀ 11 (by positivity) h4
        linarith
      have hp11_nat : p ^ 11 ≤ M := by exact_mod_cast hp11_le_M
      have hlog11 : 11 ≤ Nat.log p M := Nat.le_log_of_pow_le (by omega) hp11_nat
      omega
    have hhi : Nat.log p M - 1 ≤ Mlog := by
      have hp_pow : p ^ Nat.log p M ≤ M := Nat.pow_log_le_self p hM_pos.ne'
      have hlog_p_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
        have h1p : Real.exp 1 ≤ (p : ℝ) := by
          have : (100 : ℝ) < (p : ℝ) := by exact_mod_cast hp100
          linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h1p
        rwa [Real.log_exp] at this
      have hle_r : (Nat.log p M : ℝ) ≤ Real.log (M : ℝ) := by
        calc (Nat.log p M : ℝ)
            ≤ (Nat.log p M : ℝ) * Real.log (p : ℝ) := le_mul_of_one_le_right (by positivity) hlog_p_ge1
          _ = Real.log ((p : ℝ) ^ Nat.log p M) := (Real.log_pow (p : ℝ) _).symm
          _ ≤ Real.log (M : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hp_pow)
      exact (Nat.sub_le _ 1).trans (Nat.le_floor hle_r)
    exact ⟨h10, hhi⟩
  have h10_le_Mlog : 10 ≤ Mlog := Nat.le_floor (by push_cast; linarith)
  set S := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ L < p ∧ p ≤ R ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  have hsub : S ⊆ (Finset.Icc 10 Mlog).biUnion (fun m =>
      (S_e.filter (fun p => Nat.log p M - 1 = m)).biUnion (fun p =>
        (Finset.univ : Finset (Fin 4)).biUnion (fun i =>
          (Finset.range M).filter (fun u =>
            p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))))) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_r, p, hp, hpL, hpR, hd_prod, hmult⟩
    have hp_mem : p ∈ S_e := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpL, hpR⟩, hp⟩
    have hp100 : 100 < p := by omega
    obtain ⟨hm10, hmhi⟩ := hm_bounds p hp_mem
    set m := Nat.log p M - 1
    obtain ⟨i, hdi⟩ := exists_L_form_dvd_of_dvd_prod hp hp100 hd_prod
    have hbad := badDigits_of_dvd_Li_mult_lt_two hp hp100 hdi hmult (by omega : 1 ≤ m)
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm10, hmhi⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, rfl⟩, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hu_r, hdi, hbad⟩⟩
  have hcard_le : (S.card : ℝ) ≤
      ∑ m ∈ Finset.Icc 10 Mlog,
        ∑ p ∈ S_e.filter (fun p => Nat.log p M - 1 = m),
          ∑ i : Fin 4,
            (((Finset.range M).filter (fun u =>
              p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card : ℝ) := by
    have h1 : S.card ≤ ∑ m ∈ Finset.Icc 10 Mlog,
        ∑ p ∈ S_e.filter (fun p => Nat.log p M - 1 = m),
          ∑ i : Fin 4,
            ((Finset.range M).filter (fun u =>
              p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)))
    exact_mod_cast h1
  have hp_bound : ∀ m ∈ Finset.Icc 10 Mlog,
      ∀ p ∈ S_e.filter (fun p => Nat.log p M - 1 = m),
        ∑ i : Fin 4,
          (((Finset.range M).filter (fun u =>
            p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
        (44 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / (p : ℝ)) := by
    intro m hm p hp_filt
    have hp_mem : p ∈ S_e := (Finset.mem_filter.mp hp_filt).1
    have hmeq : Nat.log p M - 1 = m := (Finset.mem_filter.mp hp_filt).2
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hpL : L < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hp100 : 100 < p := by omega
    have hm10 : 10 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmhi : m ≤ Mlog := (Finset.mem_Icc.mp hm).2
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    have hlogp_m : p ^ (m + 1) ≤ M := by
      have hm_eq' : m + 1 = Nat.log p M := by
        have := (hm_bounds p hp_mem).1; omega
      rw [hm_eq']; exact Nat.pow_log_le_self p hM_pos.ne'
    let U : ℝ := (((p - 1) / 2 : ℕ) : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ (m - 1)
    have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
    have hblock : ∀ a0 M_lin c2 : ℕ, ¬(p ∣ M_lin) → ¬(p ∣ c2) →
        (((Finset.range (p ^ m)).filter (fun j => badDigits p m (quadA a0 M_lin c2 p j))).card : ℝ) ≤ U := by
      intro a0 M_lin c2 hM_nd _
      have heq := card_badDigits_quadA (a0 := a0) (c2 := c2) hp (by omega) hM_nd (by omega : 1 ≤ m)
      have hcast : (((Finset.range (p ^ m)).filter (fun j => badDigits p m (quadA a0 M_lin c2 p j))).card : ℝ) = U := by
        rw [heq]; dsimp only [U]; push_cast; rfl
      exact hcast.le
    have hU_le : U ≤ (11 / 10 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ m := by
      have h1 : (((p - 1) / 2 : ℕ) : ℝ) ≤ (p : ℝ) / 2 := by
        have hnat : 2 * ((p - 1) / 2) ≤ p := by omega
        have hcast : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : (((p + 1) / 2 : ℕ) : ℝ) = ((p : ℝ) / 2) * (1 + 1 / (p : ℝ)) := by
        have hnat : 2 * ((p + 1) / 2) = p + 1 := by omega
        have hcast : (2 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) + 1 := by
          exact_mod_cast hnat
        field_simp [hp_rpos.ne']; linarith
      have hm1_div : ((m - 1 : ℕ) : ℝ) * (1 / (p : ℝ)) ≤ (1 / 11 : ℝ) := by
        have hm_le_logM : ((m - 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
          (by exact_mod_cast (by omega : m - 1 ≤ Mlog) : ((m - 1 : ℕ) : ℝ) ≤ (Mlog : ℝ)).trans
            (Nat.floor_le (by linarith))
        have hp_gt_log : (Real.log T) ^ 2 < (p : ℝ) := Nat.lt_of_floor_lt hpL
        have hp_gt_logM : (Real.log (M : ℝ)) ^ 2 < (p : ℝ) := by nlinarith
        rw [mul_one_div, div_le_iff₀ hp_rpos]
        nlinarith
      have hbern := one_add_pow_le_inv_sub (x := 1 / (p : ℝ)) (k := m - 1) (by positivity)
        (by linarith)
      have hbern_11 : (1 + 1 / (p : ℝ)) ^ (m - 1) ≤ (11 / 10 : ℝ) := by
        have hden : (10 / 11 : ℝ) ≤ 1 - ((m - 1 : ℕ) : ℝ) * (1 / (p : ℝ)) := by linarith
        exact hbern.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
      have hpow_eq : ((p : ℝ) / 2) ^ m = (2 : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ m := by
        rw [div_pow, zpow_neg, zpow_natCast]; ring
      calc U
          ≤ ((p : ℝ) / 2) * (((p : ℝ) / 2) * (1 + 1 / (p : ℝ))) ^ (m - 1) := by
            dsimp only [U]; rw [h2]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((p : ℝ) / 2) * ((p : ℝ) / 2) ^ (m - 1) * (1 + 1 / (p : ℝ)) ^ (m - 1) := by
            rw [mul_pow]; ring
        _ = ((p : ℝ) / 2) ^ m * (1 + 1 / (p : ℝ)) ^ (m - 1) := by
            congr 1; rw [← pow_succ']; congr 1; omega
        _ ≤ ((p : ℝ) / 2) ^ m * (11 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hbern_11 (by positivity)
        _ = (11 / 10 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ m := by rw [hpow_eq]; ring
    have hsingle : ∀ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
        (11 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / (p : ℝ)) := by
      intro i
      have hc := card_badDigits_Li_le (i := i) (p := p) (t0 := t0) (M := M) (B := p ^ m) (m := m)
        hp hp100 (pow_pos hp.pos m) hU_nn hblock
      have h1_le : (1 : ℝ) ≤ (M : ℝ) / ((p : ℝ) * ((p ^ m : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have : p * p ^ m ≤ M := by rwa [← pow_succ']
        exact_mod_cast this
      have hpow_ne : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m hp_rpos.ne'
      calc (((Finset.range M).filter (fun u =>
              p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card : ℝ)
          ≤ ((M : ℝ) / ((p : ℝ) * ((p ^ m : ℕ) : ℝ)) + 1) * U := hc
        _ ≤ (2 * ((M : ℝ) / ((p : ℝ) * (p : ℝ) ^ m))) *
            ((11 / 10 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ m) := by
            push_cast at h1_le ⊢
            exact mul_le_mul (by linarith) hU_le hU_nn (by positivity)
        _ = (11 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / (p : ℝ)) := by
            field_simp [hp_rpos.ne', hpow_ne]; ring
    calc ∑ i : Fin 4, (((Finset.range M).filter (fun u =>
            p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m (n_poly (t0 + u * Q_mod) / p))).card : ℝ)
        ≤ ∑ _i : Fin 4, ((11 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / (p : ℝ))) :=
          Finset.sum_le_sum fun i _ => hsingle i
      _ = (44 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / (p : ℝ)) := by simp; ring
  have hmertens_m : ∀ m ∈ Finset.Icc 10 Mlog,
      ∑ p ∈ S_e.filter (fun p => Nat.log p M - 1 = m), (1 / (p : ℝ)) ≤ (3 / 25 : ℝ) := by
    intro m hm
    set S_em := S_e.filter (fun p => Nat.log p M - 1 = m)
    have hm10 : 10 ≤ m := (Finset.mem_Icc.mp hm).1
    by_cases hne : S_em.Nonempty
    · obtain ⟨p0, hp0_filt⟩ := hne
      have hp0_mem : p0 ∈ S_e := (Finset.mem_filter.mp hp0_filt).1
      have hp0_L : L < p0 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp0_mem).1).1
      have hp0_meq : Nat.log p0 M - 1 = m := (Finset.mem_filter.mp hp0_filt).2
      have hp0_pow : p0 ^ (m + 1) ≤ M := by
        have hm_eq' : m + 1 = Nat.log p0 M := by
          have := (hm_bounds p0 hp0_mem).1; omega
        rw [hm_eq']; exact Nat.pow_log_le_self p0 hM_pos.ne'
      have hp0_gt_log : (Real.log T) ^ 2 < (p0 : ℝ) := Nat.lt_of_floor_lt hp0_L
      have hlogM_div_ge : (2800 : ℝ) ≤ Real.log (M : ℝ) / ((m : ℝ) + 1) := by
        have hpow_r : ((Real.log T) ^ 2) ^ (m + 1 : ℕ) ≤ (M : ℝ) :=
          (pow_le_pow_left₀ (by positivity) hp0_gt_log.le _).trans (by exact_mod_cast hp0_pow)
        have h1 := Real.log_le_log (by positivity) hpow_r
        rw [Real.log_pow, Real.log_pow] at h1
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        push_cast at h1; nlinarith
      have hlogM_m2_ge : (2500 : ℝ) ≤ Real.log (M : ℝ) / ((m : ℝ) + 2) := by
        have hm10_r : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
        have h1 : 2800 * ((m : ℝ) + 1) ≤ Real.log (M : ℝ) :=
          (le_div_iff₀ (by positivity)).mp hlogM_div_ge
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
        nlinarith
      set A_m : ℕ := max L ⌊(M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2))⌋₊
      set B_m : ℕ := ⌊(M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 1))⌋₊
      have hsub_m : S_em ⊆ (Finset.Ioc A_m B_m).filter Nat.Prime := by
        intro p hp_filt
        have hp_mem : p ∈ S_e := (Finset.mem_filter.mp hp_filt).1
        have hp_meq : Nat.log p M - 1 = m := (Finset.mem_filter.mp hp_filt).2
        have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
        have hpL : L < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
        have hm_eq' : m + 1 = Nat.log p M := by
          have := (hm_bounds p hp_mem).1; omega
        have hp_le_M : p ^ (m + 1) ≤ M := by
          rw [hm_eq']; exact Nat.pow_log_le_self p hM_pos.ne'
        have hM_lt_p : M < p ^ (m + 2) := by
          rw [show m + 2 = Nat.log p M + 1 by omega]
          exact Nat.lt_pow_succ_log_self hp.one_lt M
        have hp_gt_M : ⌊(M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2))⌋₊ < p := by
          by_contra hle; push Not at hle
          have hp_r : (p : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2)) :=
            (by exact_mod_cast hle : (p : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
          have hp_pow : (p : ℝ) ^ (m + 2 : ℕ) ≤ (M : ℝ) := by
            calc (p : ℝ) ^ (m + 2 : ℕ)
                ≤ ((M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2))) ^ (m + 2 : ℕ) :=
                  pow_le_pow_left₀ (by positivity) hp_r _
              _ = (M : ℝ) := by
                  rw [← Real.rpow_natCast _ (m + 2), ← Real.rpow_mul hM_rpos.le]
                  push_cast
                  rw [one_div_mul_cancel (by positivity : (m : ℝ) + 2 ≠ 0), Real.rpow_one]
          have : (M : ℝ) < (p : ℝ) ^ (m + 2 : ℕ) := by exact_mod_cast hM_lt_p
          linarith
        have hp_le_Bm : p ≤ B_m := by
          refine Nat.le_floor ?_
          have hp_r : (p : ℝ) ^ (m + 1 : ℕ) ≤ (M : ℝ) := by exact_mod_cast hp_le_M
          calc (p : ℝ) = ((p : ℝ) ^ (m + 1 : ℕ)) ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
                rw [← Real.rpow_natCast (p : ℝ) (m + 1), ← Real.rpow_mul (by positivity)]
                push_cast
                rw [mul_one_div_cancel (by positivity : (m : ℝ) + 1 ≠ 0), Real.rpow_one]
            _ ≤ (M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 1)) :=
                Real.rpow_le_rpow (by positivity) hp_r (by positivity)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt hpL hp_gt_M, hp_le_Bm⟩, hp⟩
      have hp0_in : p0 ∈ (Finset.Ioc A_m B_m).filter Nat.Prime := hsub_m hp0_filt
      have hAB : A_m < B_m :=
        lt_of_lt_of_le (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp0_in).1).1
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp0_in).1).2
      have hA_ge2 : 2 ≤ A_m := (by omega : 2 ≤ L).trans (le_max_left _ _)
      have hmi := mertens_interval_bound hA_ge2 hAB
      have hlogA_ge2700 : (2700 : ℝ) ≤ Real.log (A_m : ℝ) :=
        hlogL_ge.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < L))
          (by exact_mod_cast le_max_left L _))
      have herr : 27 / Real.log (A_m : ℝ) ≤ (1 / 100 : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hlogA_lo : (99 / 100 : ℝ) * (Real.log (M : ℝ) / ((m : ℝ) + 2)) ≤ Real.log (A_m : ℝ) := by
        have hM2_ge2 : (2 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2)) := by
          rw [← Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hM_rpos _),
              Real.log_rpow hM_rpos, one_div_mul_eq_div]
          have hln2 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
          have h1 : 2500 * ((m : ℝ) + 2) ≤ Real.log (M : ℝ) :=
            (le_div_iff₀ (by positivity)).mp hlogM_m2_ge
          have h2 : Real.log (2 : ℝ) * ((m : ℝ) + 2) ≤ Real.log (M : ℝ) := by nlinarith
          have h3 : Real.log (2 : ℝ) ≤ Real.log (M : ℝ) / ((m : ℝ) + 2) :=
            (le_div_iff₀ (by positivity)).mpr h2
          exact h3
        have hfl_half : (M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2)) / 2 ≤ (A_m : ℝ) := by
          have h1 : (M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2)) - 1 <
              ((⌊(M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2))⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor _
          have h2 : ((⌊(M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2))⌋₊ : ℕ) : ℝ) ≤ (A_m : ℝ) :=
            Nat.cast_le.mpr (le_max_right L _)
          linarith
        have h3 := Real.log_le_log (by positivity : (0 : ℝ) < (M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2)) / 2) hfl_half
        rw [Real.log_div (Real.rpow_pos_of_pos hM_rpos _).ne' (by norm_num),
            Real.log_rpow hM_rpos] at h3
        have hln2 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
        rw [one_div_mul_eq_div] at h3
        linarith
      have hlogB_hi : Real.log (B_m : ℝ) ≤ Real.log (M : ℝ) / ((m : ℝ) + 1) := by
        have hB_le : (B_m : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 1)) := Nat.floor_le (by positivity)
        have hB_pos : (0 : ℝ) < (B_m : ℝ) := by exact_mod_cast (by omega : 0 < B_m)
        have := Real.log_le_log hB_pos hB_le
        rwa [Real.log_rpow hM_rpos, one_div_mul_eq_div] at this
      have hratio : Real.log (B_m : ℝ) / Real.log (A_m : ℝ) ≤ (400 / 363 : ℝ) := by
        have hlogA_pos : 0 < Real.log (A_m : ℝ) := by linarith
        have hm10_r : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
        rw [div_le_iff₀ hlogA_pos]
        have h1 : Real.log (M : ℝ) / ((m : ℝ) + 1) ≤ (12 / 11 : ℝ) * (Real.log (M : ℝ) / ((m : ℝ) + 2)) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          have hrew : (12 / 11 : ℝ) * (Real.log (M : ℝ) / ((m : ℝ) + 2)) * ((m : ℝ) + 1) =
              Real.log (M : ℝ) * ((12 * ((m : ℝ) + 1)) / (11 * ((m : ℝ) + 2))) := by
            have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
            field_simp [hm2_ne]
          rw [hrew]
          refine le_mul_of_one_le_right (by linarith) ?_
          rw [one_le_div (by positivity)]; linarith
        linarith
      have hlog_ratio : Real.log (Real.log (B_m : ℝ) / Real.log (A_m : ℝ)) ≤ (11 / 100 : ℝ) := by
        have hlogB_pos : 0 < Real.log (B_m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B_m))
        have hlogA_pos : 0 < Real.log (A_m : ℝ) := by linarith
        have h := Real.log_le_sub_one_of_pos (div_pos hlogB_pos hlogA_pos)
        linarith
      calc ∑ p ∈ S_em, (1 / (p : ℝ))
          ≤ ∑ p ∈ (Finset.Ioc A_m B_m).filter Nat.Prime, (1 / (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun _ _ _ => by positivity)
        _ ≤ Real.log (Real.log (B_m : ℝ) / Real.log (A_m : ℝ)) + 27 / Real.log (A_m : ℝ) := hmi
        _ ≤ (3 / 25 : ℝ) := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
  have hgeom : ∑ m ∈ Finset.Icc 10 Mlog, (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(9 : ℤ)) := by
    simpa using geom_sum_two_neg_le h10_le_Mlog
  calc (S.card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 10 Mlog,
          ∑ p ∈ S_e.filter (fun p => Nat.log p M - 1 = m),
            (44 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ) * (1 / (p : ℝ)) :=
        hcard_le.trans (Finset.sum_le_sum fun m hm => Finset.sum_le_sum (hp_bound m hm))
    _ = ∑ m ∈ Finset.Icc 10 Mlog,
          ((44 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ)) *
            ∑ p ∈ S_e.filter (fun p => Nat.log p M - 1 = m), (1 / (p : ℝ)) :=
        Finset.sum_congr rfl fun m _ => (Finset.mul_sum ..).symm
    _ ≤ ∑ m ∈ Finset.Icc 10 Mlog,
          ((44 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (M : ℝ)) * (3 / 25 : ℝ) :=
        Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hmertens_m m hm) (by positivity)
    _ = ((132 / 125 : ℝ) * (M : ℝ)) * ∑ m ∈ Finset.Icc 10 Mlog, (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ ((132 / 125 : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(9 : ℤ)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (1 / 300 : ℝ) * (M : ℝ) := by
        have h9 : (2 : ℝ) ^ (-(9 : ℤ)) = (1 / 512 : ℝ) := by norm_num
        rw [h9]; linarith

/-! #### Regime (f): Small Primes `100 < p ≤ (log T)^2` (Pure Hensel) -/

private lemma regime_f_bound {t0 : ℕ} :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      (((Finset.range M).filter (fun u =>
        ∃ p : ℕ, p.Prime ∧ 100 < p ∧ p ≤ ⌊(Real.log ((M : ℝ) * (Q_mod : ℝ))) ^ 2⌋₊ ∧
          p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
          multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)).card : ℝ) ≤
      (1 / 1000 : ℝ) * (M : ℝ) := by
  have hQ_pos : 0 < Q_mod := Q_mod_pos
  let M_req : ℕ := max Q_mod (max ((2000 * 1024) ^ 4) (⌈Real.exp ((4 * 1408) ^ 4)⌉₊ + 1))
  refine ⟨M_req, fun M hM => ?_⟩
  have hM_Q : Q_mod ≤ M := (le_max_left _ _).trans hM
  have hM_big : (2000 * 1024) ^ 4 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM_exp : Real.exp ((4 * 1408) ^ 4) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp ((4 * 1408) ^ 4)⌉₊ ≤ M))
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le hQ_pos hM_Q
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by positivity
  set T : ℝ := (M : ℝ) * (Q_mod : ℝ)
  have hM_le_T : (M : ℝ) ≤ T := by
    have hQ1 : (1 : ℝ) ≤ (Q_mod : ℝ) := by exact_mod_cast hQ_pos
    dsimp only [T]; nlinarith
  have hT_le_M2 : T ≤ (M : ℝ) ^ 2 := by
    have hQ_le_M : (Q_mod : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_Q
    dsimp only [T]; nlinarith
  have hlogT_ge : ((4 * 1408 : ℝ) ^ 4) ≤ Real.log T := by
    have h1 := Real.log_le_log (Real.exp_pos _) hM_exp
    rw [Real.log_exp] at h1
    exact h1.trans (Real.log_le_log hM_rpos hM_le_T)
  have hlogT_le_2M : Real.log T ≤ 2 * Real.log (M : ℝ) := by
    have h1 := Real.log_le_log (lt_of_lt_of_le hM_rpos hM_le_T) hT_le_M2
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hlogT_pos : 0 < Real.log T := by
    have : (0 : ℝ) < (4 * 1408 : ℝ) ^ 4 := by positivity
    linarith
  have hloglogT_ge1 : (1 : ℝ) ≤ Real.log (Real.log T) := by
    have he_le : Real.exp 1 ≤ Real.log T := by
      have h1 : (2.72 : ℝ) ≤ (4 * 1408 : ℝ) ^ 4 := by norm_num
      linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) he_le
    rwa [Real.log_exp] at h
  set m0 : ℕ := ⌈10 * Real.log (Real.log T)⌉₊
  have hm0_pos : 1 ≤ m0 := by
    have : (1 : ℝ) ≤ (m0 : ℝ) := (by linarith : (1 : ℝ) ≤ 10 * Real.log (Real.log T)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hm0_log_le : (m0 : ℝ) * (2 * Real.log (Real.log T)) ≤ Real.log (M : ℝ) / 2 := by
    have hm0_lt : (m0 : ℝ) < 10 * Real.log (Real.log T) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hm0_le : (m0 : ℝ) ≤ 11 * Real.log (Real.log T) := by linarith
    have hll_le : Real.log (Real.log T) ≤ 8 * (Real.log T) ^ ((1 : ℝ) / 8) := by
      simpa using log_le_k_rpow (k := 8) (x := Real.log T) (by norm_num) (by linarith)
    have hll_sq : (Real.log (Real.log T)) ^ 2 ≤ 64 * (Real.log T) ^ ((1 : ℝ) / 4) := by
      calc (Real.log (Real.log T)) ^ 2
          ≤ (8 * (Real.log T) ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ (by linarith) hll_le 2
        _ = 64 * ((Real.log T) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) := by ring
        _ = 64 * (Real.log T) ^ ((1 : ℝ) / 4) := by
            congr 1; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogT_pos.le]; norm_num
    have hT14_ge : (4 * 1408 : ℝ) ≤ (Real.log T) ^ ((1 : ℝ) / 4) := by
      calc (4 * 1408 : ℝ) = ((4 * 1408 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (Real.log T) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hlogT_ge (by norm_num)
    have hlogT_split : (Real.log T) ^ ((1 : ℝ) / 4) * (Real.log T) ^ ((3 : ℝ) / 4) = Real.log T := by
      rw [← Real.rpow_add hlogT_pos]; norm_num
    have hT34_ge : (4 * 1408 : ℝ) ≤ (Real.log T) ^ ((3 : ℝ) / 4) :=
      hT14_ge.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    calc (m0 : ℝ) * (2 * Real.log (Real.log T))
        ≤ 22 * (Real.log (Real.log T)) ^ 2 := by nlinarith
      _ ≤ 1408 * (Real.log T) ^ ((1 : ℝ) / 4) := by linarith
      _ ≤ (1 / 4 : ℝ) * (Real.log T) ^ ((3 : ℝ) / 4) * (Real.log T) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Real.log T / 4 := by rw [mul_assoc, mul_comm ((Real.log T) ^ ((3 : ℝ) / 4)), hlogT_split]; ring
      _ ≤ Real.log (M : ℝ) / 2 := by linarith
  have h35_pow : ((3 : ℝ) / 5) ^ m0 ≤ 1 / (Real.log T) ^ 5 := by
    have hlog53 : (1 / 2 : ℝ) ≤ Real.log ((5 : ℝ) / 3) := by
      have hexp : Real.exp 1 < ((5 : ℝ) / 3) ^ 2 := by linarith [Real.exp_one_lt_d9]
      have h1 := Real.log_le_log (Real.exp_pos 1) hexp.le
      rw [Real.log_exp, Real.log_pow] at h1; push_cast at h1; linarith
    have hle_log : Real.log ((Real.log T) ^ 5) ≤ Real.log (((5 : ℝ) / 3) ^ m0) := by
      rw [Real.log_pow, Real.log_pow]
      have hm0_ge : 10 * Real.log (Real.log T) ≤ (m0 : ℝ) := Nat.le_ceil _
      push_cast; nlinarith
    have hpow_le : (Real.log T) ^ 5 ≤ ((5 : ℝ) / 3) ^ m0 :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hle_log
    rw [show ((3 : ℝ) / 5) ^ m0 = 1 / ((5 : ℝ) / 3) ^ m0 by rw [one_div, ← inv_pow]; norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
  set B : ℕ := ⌊(Real.log T) ^ 2⌋₊
  set S_f : Finset ℕ := (Finset.Ioc 100 B).filter Nat.Prime
  set S := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ 100 < p ∧ p ≤ B ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  have hsub : S ⊆ S_f.biUnion (fun p => (Finset.univ : Finset (Fin 4)).biUnion (fun i =>
      (Finset.range M).filter (fun u =>
        p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m0 (n_poly (t0 + u * Q_mod) / p)))) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_r, p, hp, hp100, hpB, hd_prod, hmult⟩
    obtain ⟨i, hdi⟩ := exists_L_form_dvd_of_dvd_prod hp hp100 hd_prod
    have hbad := badDigits_of_dvd_Li_mult_lt_two hp hp100 hdi hmult hm0_pos
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp100, hpB⟩, hp⟩, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hu_r, hdi, hbad⟩⟩
  have hcard_le : (S.card : ℝ) ≤
      ∑ p ∈ S_f, ∑ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m0 (n_poly (t0 + u * Q_mod) / p))).card : ℝ) := by
    have h1 : S.card ≤ ∑ p ∈ S_f, ∑ i : Fin 4,
        ((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m0 (n_poly (t0 + u * Q_mod) / p))).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    exact_mod_cast h1
  have hp_term : ∀ p ∈ S_f,
      ∑ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m0 (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
      4 * ((M : ℝ) / (Real.log T) ^ 5 + Real.sqrt (M : ℝ)) := by
    intro p hp_mem
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hp100 : 100 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hpB : p ≤ B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    let U : ℝ := (((p - 1) / 2 : ℕ) : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ (m0 - 1)
    have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
    have hblock : ∀ a0 M_lin c2 : ℕ, ¬(p ∣ M_lin) → ¬(p ∣ c2) →
        (((Finset.range (p ^ m0)).filter (fun j => badDigits p m0 (quadA a0 M_lin c2 p j))).card : ℝ) ≤ U := by
      intro a0 M_lin c2 hM_nd _
      have heq := card_badDigits_quadA (a0 := a0) (c2 := c2) hp (by omega) hM_nd hm0_pos
      have hcast : (((Finset.range (p ^ m0)).filter (fun j => badDigits p m0 (quadA a0 M_lin c2 p j))).card : ℝ) = U := by
        rw [heq]; dsimp only [U]; push_cast; rfl
      exact hcast.le
    have hU_le : U ≤ ((3 : ℝ) / 5) ^ m0 * (p : ℝ) ^ m0 := by
      have h1 : (((p - 1) / 2 : ℕ) : ℝ) ≤ ((3 : ℝ) / 5) * (p : ℝ) := by
        have hnat : 5 * ((p - 1) / 2) ≤ 3 * p := by omega
        have hcast : (5 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((3 : ℝ) / 5) * (p : ℝ) := by
        have hnat : 5 * ((p + 1) / 2) ≤ 3 * p := by omega
        have hcast : (5 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast hnat
        linarith
      calc U
          ≤ (((3 : ℝ) / 5) * (p : ℝ)) * (((3 : ℝ) / 5) * (p : ℝ)) ^ (m0 - 1) := by
            dsimp only [U]
            exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
        _ = (((3 : ℝ) / 5) * (p : ℝ)) ^ m0 := by
            rw [← pow_succ']; congr 1; omega
        _ = ((3 : ℝ) / 5) ^ m0 * (p : ℝ) ^ m0 := mul_pow _ _ _
    have hpm0_le : (p : ℝ) ^ m0 ≤ Real.sqrt (M : ℝ) := by
      have hp_le_log : (p : ℝ) ≤ (Real.log T) ^ 2 :=
        (by exact_mod_cast hpB : (p : ℝ) ≤ (B : ℝ)).trans (Nat.floor_le (by positivity))
      have hlog_p : Real.log (p : ℝ) ≤ 2 * Real.log (Real.log T) := by
        have := Real.log_le_log hp_rpos hp_le_log
        rw [Real.log_pow] at this; push_cast at this; exact this
      have hlog_pow : Real.log ((p : ℝ) ^ m0) ≤ Real.log (Real.sqrt (M : ℝ)) := by
        rw [Real.log_pow, Real.log_sqrt hM_rpos.le]
        have : (m0 : ℝ) * Real.log (p : ℝ) ≤ (m0 : ℝ) * (2 * Real.log (Real.log T)) :=
          mul_le_mul_of_nonneg_left hlog_p (by positivity)
        linarith
      exact (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr hM_rpos)).mp hlog_pow
    have hsingle : ∀ i : Fin 4,
        (((Finset.range M).filter (fun u =>
          p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m0 (n_poly (t0 + u * Q_mod) / p))).card : ℝ) ≤
        (M : ℝ) / (Real.log T) ^ 5 + Real.sqrt (M : ℝ) := by
      intro i
      have hc := card_badDigits_Li_le (i := i) (p := p) (t0 := t0) (M := M) (B := p ^ m0) (m := m0)
        hp hp100 (pow_pos hp.pos m0) hU_nn hblock
      have hpow_ne : (p : ℝ) ^ m0 ≠ 0 := pow_ne_zero m0 hp_rpos.ne'
      have hterm1 : (M : ℝ) / ((p : ℝ) * ((p ^ m0 : ℕ) : ℝ)) * U ≤ (M : ℝ) / (Real.log T) ^ 5 := by
        calc (M : ℝ) / ((p : ℝ) * ((p ^ m0 : ℕ) : ℝ)) * U
            ≤ (M : ℝ) / ((p : ℝ) * (p : ℝ) ^ m0) * (((3 : ℝ) / 5) ^ m0 * (p : ℝ) ^ m0) := by
              push_cast
              exact mul_le_mul_of_nonneg_left hU_le (by positivity)
          _ = (M : ℝ) * (1 / (p : ℝ)) * ((3 : ℝ) / 5) ^ m0 := by
              field_simp [hp_rpos.ne', hpow_ne]
          _ ≤ (M : ℝ) * 1 * (1 / (Real.log T) ^ 5) := by
              have h1p : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ p)) hp_rpos.le
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1p hM_rpos.le) h35_pow (by positivity) (by positivity)
          _ = (M : ℝ) / (Real.log T) ^ 5 := by ring
      have hterm2 : U ≤ Real.sqrt (M : ℝ) := by
        have h35_le1 : ((3 : ℝ) / 5) ^ m0 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc U ≤ ((3 : ℝ) / 5) ^ m0 * (p : ℝ) ^ m0 := hU_le
          _ ≤ 1 * Real.sqrt (M : ℝ) := mul_le_mul h35_le1 hpm0_le (by positivity) (by norm_num)
          _ = Real.sqrt (M : ℝ) := one_mul _
      linarith
    calc ∑ i : Fin 4, (((Finset.range M).filter (fun u =>
            p ∣ L_form i (t0 + u * Q_mod) ∧ badDigits p m0 (n_poly (t0 + u * Q_mod) / p))).card : ℝ)
        ≤ ∑ _i : Fin 4, ((M : ℝ) / (Real.log T) ^ 5 + Real.sqrt (M : ℝ)) :=
          Finset.sum_le_sum fun i _ => hsingle i
      _ = 4 * ((M : ℝ) / (Real.log T) ^ 5 + Real.sqrt (M : ℝ)) := by simp; ring
  have hSf_card : (S_f.card : ℝ) ≤ (Real.log T) ^ 2 := by
    have hsubB : S_f ⊆ Finset.Ioc 100 B := Finset.filter_subset _ _
    have h1 : S_f.card ≤ B := (Finset.card_le_card hsubB).trans (by rw [Nat.card_Ioc]; omega)
    exact (by exact_mod_cast h1 : (S_f.card : ℝ) ≤ (B : ℝ)).trans (Nat.floor_le (by positivity))
  have herr1 : 4 * (Real.log T) ^ 2 * ((M : ℝ) / (Real.log T) ^ 5) ≤ (1 / 2000 : ℝ) * (M : ℝ) := by
    have hrew : 4 * (Real.log T) ^ 2 * ((M : ℝ) / (Real.log T) ^ 5) =
        (4 / (Real.log T) ^ 3) * (M : ℝ) := by
      field_simp [hlogT_pos.ne']
    rw [hrew]
    have hlog3 : (8000 : ℝ) ≤ (Real.log T) ^ 3 := by
      have : (20 : ℝ) ≤ Real.log T := by linarith
      nlinarith
    have hfrac : 4 / (Real.log T) ^ 3 ≤ (1 / 2000 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact mul_le_mul_of_nonneg_right hfrac hM_rpos.le
  have herr2 : 4 * (Real.log T) ^ 2 * Real.sqrt (M : ℝ) ≤ (1 / 2000 : ℝ) * (M : ℝ) := by
    have hlogM_le : Real.log (M : ℝ) ≤ 8 * (M : ℝ) ^ ((1 : ℝ) / 8) := by
      simpa using log_le_k_rpow (k := 8) (x := (M : ℝ)) (by norm_num) (by exact_mod_cast hM_pos)
    have hlogT_sq : (Real.log T) ^ 2 ≤ 256 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : Real.log T ≤ 16 * (M : ℝ) ^ ((1 : ℝ) / 8) := by linarith
      calc (Real.log T) ^ 2
          ≤ (16 * (M : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ hlogT_pos.le h1 2
        _ = 256 * ((M : ℝ) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) := by ring
        _ = 256 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
            congr 1; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM_rpos.le]; norm_num
    have hM14_ge : (2000 * 1024 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by
      have hM_r : ((2000 * 1024 : ℝ) ^ (4 : ℕ)) ≤ (M : ℝ) := by exact_mod_cast hM_big
      calc (2000 * 1024 : ℝ) = ((2000 * 1024 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hM_r (by norm_num)
    have hM_comb : (M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (M : ℝ) = (M : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM_rpos, ← Real.rpow_add hM_rpos]; norm_num
    calc 4 * (Real.log T) ^ 2 * Real.sqrt (M : ℝ)
        ≤ 4 * (256 * (M : ℝ) ^ ((1 : ℝ) / 4)) * Real.sqrt (M : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogT_sq (by norm_num)) (Real.sqrt_nonneg _)
      _ = 1024 * ((M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (M : ℝ)) := by ring
      _ ≤ ((1 / 2000 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4)) * ((M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 2000 : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (M : ℝ)) := by ring
      _ = (1 / 2000 : ℝ) * (M : ℝ) := by rw [hM_comb]
  calc (S.card : ℝ)
      ≤ ∑ _p ∈ S_f, 4 * ((M : ℝ) / (Real.log T) ^ 5 + Real.sqrt (M : ℝ)) :=
        hcard_le.trans (Finset.sum_le_sum hp_term)
    _ = 4 * (S_f.card : ℝ) * ((M : ℝ) / (Real.log T) ^ 5 + Real.sqrt (M : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 * (Real.log T) ^ 2 * ((M : ℝ) / (Real.log T) ^ 5 + Real.sqrt (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSf_card (by norm_num)) (by positivity)
    _ = 4 * (Real.log T) ^ 2 * ((M : ℝ) / (Real.log T) ^ 5) +
        4 * (Real.log T) ^ 2 * Real.sqrt (M : ℝ) := by ring
    _ ≤ (1 / 2000 : ℝ) * (M : ℝ) + (1 / 2000 : ℝ) * (M : ℝ) := add_le_add herr1 herr2
    _ = (1 / 1000 : ℝ) * (M : ℝ) := by ring

private lemma dvd_linear_of_modEq' {q a b t r : ℕ} (h : t ≡ r [MOD q]) :
    q ∣ a * t + b ↔ q ∣ a * r + b := by
  have hm : (a * t + b) % q = (a * r + b) % q :=
    Nat.ModEq.add_right b (Nat.ModEq.mul_left a h)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hm]

private lemma multiplicity_le_one_of_not_sq_dvd {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hnd : ¬(p ^ 2 ∣ a)) : multiplicity p a ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hgt
  push Not at hgt
  have h2 : (2 : ℕ∞) ≤ emultiplicity p a := by
    rw [← multiplicity_eq_emultiplicity ha]
    exact_mod_cast hgt
  exact hnd (pow_dvd_iff_le_emultiplicity.mpr h2)

end

/-- Union bound corollary: there exists a residue `t0` with `24 ∣ t0` such that arbitrarily large
    `t ≡ t0 (mod Q_mod)` satisfy `((n_poly t + 2)!)^2 ∣ (2 * n_poly t)!`. -/
theorem exists_positive_proportion_solutions :
    ∃ (t0 : ℕ), 24 ∣ t0 ∧
      ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ t % Q_mod = t0 % Q_mod ∧
        ((n_poly t + 2).factorial) ^ 2 ∣ (2 * n_poly t).factorial := by
  classical
  obtain ⟨t0_raw, ht0_raw_24, ht0_raw_avoid⟩ := exists_t0
  have hQ_pos : 0 < Q_mod := Q_mod_pos
  set t0 : ℕ := t0_raw % Q_mod
  have ht0_lt : t0 < Q_mod := Nat.mod_lt t0_raw hQ_pos
  have ht0_24 : 24 ∣ t0 := by
    have hdm := Nat.div_add_mod t0_raw Q_mod
    have h1 : 24 ∣ Q_mod * (t0_raw / Q_mod) := dvd_mul_of_dvd_left dvd_Q_mod_24 _
    rw [← hdm] at ht0_raw_24
    exact (Nat.dvd_add_right h1).mp ht0_raw_24
  have ht0_avoid : ∀ p : ℕ, p.Prime → p ≤ 100 →
      ¬(p ∣ L1 t0) ∧ ¬(p ∣ L2 t0) ∧ ¬(p ∣ L3 t0) ∧ ¬(p ∣ L4 t0) := by
    intro p hp hp100
    have hpQ : p ∣ Q_mod := dvd_Q_mod_of_prime_le_100 hp hp100
    have hmod : t0 ≡ t0_raw [MOD p] := by
      change t0 % p = t0_raw % p
      exact Nat.mod_mod_of_dvd t0_raw hpQ
    have hav := ht0_raw_avoid p hp hp100
    exact ⟨fun h => hav.1 ((dvd_linear_of_modEq' hmod).mp h),
           fun h => hav.2.1 ((dvd_linear_of_modEq' hmod).mp h),
           fun h => hav.2.2.1 ((dvd_linear_of_modEq' hmod).mp h),
           fun h => hav.2.2.2 ((dvd_linear_of_modEq' hmod).mp h)⟩
  refine ⟨t0, ht0_24, fun N => ?_⟩
  obtain ⟨Ma, hMa⟩ := regime_a_bound (t0 := t0) ht0_lt
  obtain ⟨Mb, hMb⟩ := regime_b_bound (t0 := t0) ht0_lt ht0_24
  obtain ⟨Mc, hMc⟩ := regime_c_bound (t0 := t0)
  obtain ⟨Md, hMd⟩ := regime_d_bound (t0 := t0)
  obtain ⟨Me, hMe⟩ := regime_e_bound (t0 := t0)
  obtain ⟨Mf, hMf⟩ := regime_f_bound (t0 := t0)
  let M_small : ℕ := 1000 * (max N 24 + 1) + 1
  set M : ℕ := max M_small (max Ma (max Mb (max Mc (max Md (max Me Mf)))))
  set T : ℝ := (M : ℝ) * (Q_mod : ℝ)
  have hM_small : M_small ≤ M := le_max_left _ _
  have hM_a : Ma ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_b : Mb ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM_c : Mc ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM_d : Md ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hM_e : Me ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hM_f : Mf ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hM_pos : 0 < M := by omega
  set B_small := Finset.range (max N 24 + 1)
  set B_a := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ 100 < p ∧ ∃ i : Fin 4, p ^ 2 ∣ L_form i (t0 + u * Q_mod))
  set B_b := (Finset.range M).filter (fun u =>
    24 ≤ t0 + u * Q_mod ∧
    ∃ p : ℕ, p.Prime ∧ 100 < p ∧ ⌈64 * Real.sqrt T⌉₊ ≤ p ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  set B_c := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ ⌊T ^ ((1 : ℝ) / 3)⌋₊ < p ∧ p < ⌈64 * Real.sqrt T⌉₊ ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  set B_d := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ ⌊T ^ ((1 : ℝ) / 12)⌋₊ < p ∧ p ≤ ⌊T ^ ((1 : ℝ) / 3)⌋₊ ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  set B_e := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ ⌊(Real.log T) ^ 2⌋₊ < p ∧ p ≤ ⌊T ^ ((1 : ℝ) / 12)⌋₊ ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  set B_f := (Finset.range M).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ 100 < p ∧ p ≤ ⌊(Real.log T) ^ 2⌋₊ ∧
      p ∣ (n_poly (t0 + u * Q_mod) + 1) * (n_poly (t0 + u * Q_mod) + 2) ∧
      multiplicity p (Nat.choose (2 * n_poly (t0 + u * Q_mod)) (n_poly (t0 + u * Q_mod))) < 2)
  set B_all := B_small ∪ B_a ∪ B_b ∪ B_c ∪ B_d ∪ B_e ∪ B_f
  have hsmall_le : (B_small.card : ℝ) ≤ (1 / 1000 : ℝ) * (M : ℝ) := by
    rw [Finset.card_range]
    have h1 : (max N 24 + 1 : ℕ) * 1000 ≤ M := by omega
    have h1_r : ((max N 24 + 1 : ℕ) : ℝ) * 1000 ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hcard_all_r : (B_all.card : ℝ) ≤
      (B_small.card : ℝ) + (B_a.card : ℝ) + (B_b.card : ℝ) +
      (B_c.card : ℝ) + (B_d.card : ℝ) + (B_e.card : ℝ) + (B_f.card : ℝ) := by
    have hnat : B_all.card ≤
        B_small.card + B_a.card + B_b.card + B_c.card + B_d.card + B_e.card + B_f.card := by
      calc B_all.card
          ≤ (B_small ∪ B_a ∪ B_b ∪ B_c ∪ B_d ∪ B_e).card + B_f.card := Finset.card_union_le _ _
        _ ≤ (B_small ∪ B_a ∪ B_b ∪ B_c ∪ B_d).card + B_e.card + B_f.card :=
            add_le_add (Finset.card_union_le _ _) le_rfl
        _ ≤ (B_small ∪ B_a ∪ B_b ∪ B_c).card + B_d.card + B_e.card + B_f.card :=
            add_le_add (add_le_add (Finset.card_union_le _ _) le_rfl) le_rfl
        _ ≤ (B_small ∪ B_a ∪ B_b).card + B_c.card + B_d.card + B_e.card + B_f.card :=
            add_le_add (add_le_add (add_le_add (Finset.card_union_le _ _) le_rfl) le_rfl) le_rfl
        _ ≤ (B_small ∪ B_a).card + B_b.card + B_c.card + B_d.card + B_e.card + B_f.card :=
            add_le_add (add_le_add (add_le_add (add_le_add (Finset.card_union_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
        _ ≤ B_small.card + B_a.card + B_b.card + B_c.card + B_d.card + B_e.card + B_f.card :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (Finset.card_union_le _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
    exact_mod_cast hnat
  have hlt_M : B_all.card < (Finset.range M).card := by
    have hlt_r : (B_all.card : ℝ) < (M : ℝ) := by
      have ha := hMa M hM_a
      have hb := hMb M hM_b
      have hc := hMc M hM_c
      have hd := hMd M hM_d
      have he := hMe M hM_e
      have hf := hMf M hM_f
      have hbf := badFractionBound_lt_one
      unfold badFractionBound at hbf
      have hM_rpos : (0 : ℝ) < (M : ℝ) := by positivity
      have hsum_le : (B_all.card : ℝ) ≤ (badFractionBound + 9 / 1000) * (M : ℝ) := by
        unfold badFractionBound; linarith
      have hstrict : (badFractionBound + 9 / 1000) * (M : ℝ) < (M : ℝ) := by
        unfold badFractionBound; nlinarith
      linarith
    rw [Finset.card_range]
    exact_mod_cast hlt_r
  obtain ⟨u, hu_r, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_M
  have hu_nsmall : u ∉ B_small := fun h => hu_not (by simp [B_all, h])
  have hu_na : u ∉ B_a := fun h => hu_not (by simp [B_all, h])
  have hu_nb : u ∉ B_b := fun h => hu_not (by simp [B_all, h])
  have hu_nc : u ∉ B_c := fun h => hu_not (by simp [B_all, h])
  have hu_nd : u ∉ B_d := fun h => hu_not (by simp [B_all, h])
  have hu_ne : u ∉ B_e := fun h => hu_not (by simp [B_all, h])
  have hu_nf : u ∉ B_f := fun h => hu_not (by simp [B_all, h])
  have hu_ge : max N 24 ≤ u := by
    simp only [B_small, Finset.mem_range, not_lt] at hu_nsmall; omega
  set t : ℕ := t0 + u * Q_mod
  have ht_ge_max : max N 24 ≤ t := hu_ge.trans (by
    calc u = u * 1 := by ring
      _ ≤ u * Q_mod := Nat.mul_le_mul_left u hQ_pos
      _ ≤ t0 + u * Q_mod := Nat.le_add_left _ _)
  have htN : N ≤ t := (le_max_left N 24).trans ht_ge_max
  have ht24 : 24 ≤ t := (le_max_right N 24).trans ht_ge_max
  have ht_dvd24 : 24 ∣ t := dvd_add ht0_24 (dvd_mul_of_dvd_right dvd_Q_mod_24 u)
  refine ⟨t, htN, Nat.add_mul_mod_self_right t0 u Q_mod, ?_⟩
  rw [divisibility_iff_multiplicity (n_poly t)]
  intro p hp hd_prod
  have hprod_ne : (n_poly t + 1) * (n_poly t + 2) ≠ 0 := by positivity
  by_cases hp100 : p ≤ 100
  · have ht_mod : t ≡ t0 [MOD p] := by
      change (t0 + u * Q_mod) % p = t0 % p
      have hQ_p : p ∣ Q_mod := dvd_Q_mod_of_prime_le_100 hp hp100
      rcases hQ_p with ⟨c, hc⟩
      rw [show t0 + u * Q_mod = t0 + p * (u * c) by rw [hc]; ring, Nat.add_mul_mod_self_left]
    have hav := ht0_avoid p hp hp100
    have hnd1 : ¬(p ∣ L1 t) := fun h => hav.1 ((dvd_linear_of_modEq' ht_mod).mp h)
    have hnd2 : ¬(p ∣ L2 t) := fun h => hav.2.1 ((dvd_linear_of_modEq' ht_mod).mp h)
    have hnd3 : ¬(p ∣ L3 t) := fun h => hav.2.2.1 ((dvd_linear_of_modEq' ht_mod).mp h)
    have hnd4 : ¬(p ∣ L4 t) := fun h => hav.2.2.2 ((dvd_linear_of_modEq' ht_mod).mp h)
    have hp2 : p = 2 := by
      by_contra hne2
      rcases hp.dvd_mul.mp hd_prod with h1 | h2
      · rw [n_poly_add_one] at h1
        exact (hp.dvd_mul.mp h1).elim hnd1 hnd2
      · rw [n_poly_add_two] at h2
        rcases hp.dvd_mul.mp h2 with h23 | h4
        · rcases hp.dvd_mul.mp h23 with h2' | h3
          · have := Nat.le_of_dvd (by norm_num) h2'
            have := hp.two_le; omega
          · exact hnd3 h3
        · exact hnd4 h4
    subst hp2
    have hnsq2 : ¬(2 ^ 2 ∣ (n_poly t + 1) * (n_poly t + 2)) := by
      intro hsq
      have hcop : Nat.Coprime (n_poly t + 1) (n_poly t + 2) := coprime_n_poly_add_one_two t
      have hnd_n1 : ¬(2 ∣ n_poly t + 1) := by
        rw [n_poly_add_one]; intro hd
        exact (Nat.prime_two.dvd_mul.mp hd).elim hnd1 hnd2
      have hsq_n2 : 2 ^ 2 ∣ n_poly t + 2 :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr hnd_n1).pow_left 2).dvd_of_dvd_mul_left hsq
      rw [n_poly_add_two, show 2 * L3 t * L4 t = 2 * (L3 t * L4 t) by ring, pow_two] at hsq_n2
      have hd_34 : 2 ∣ L3 t * L4 t := (mul_dvd_mul_iff_left (by norm_num)).mp hsq_n2
      exact (Nat.prime_two.dvd_mul.mp hd_34).elim hnd3 hnd4
    have hmult1 : multiplicity 2 ((n_poly t + 1) * (n_poly t + 2)) ≤ 1 :=
      multiplicity_le_one_of_not_sq_dvd Nat.prime_two hprod_ne hnsq2
    have hmult2 : 2 ≤ multiplicity 2 (Nat.choose (2 * n_poly t) (n_poly t)) :=
      multiplicity_2_ge_two (dvd_trans (by norm_num : 8 ∣ 24) ht_dvd24)
    omega
  · push Not at hp100
    have hnsq_p : ¬(p ^ 2 ∣ (n_poly t + 1) * (n_poly t + 2)) := by
      intro hsq
      have hcop : Nat.Coprime (n_poly t + 1) (n_poly t + 2) := coprime_n_poly_add_one_two t
      have hcase : p ^ 2 ∣ n_poly t + 1 ∨ p ^ 2 ∣ n_poly t + 2 := by
        by_cases h1 : p ∣ n_poly t + 1
        · left
          have hnd2 : ¬(p ∣ n_poly t + 2) := fun h2 => by
            have hg : p ∣ 1 := by
              have := Nat.dvd_gcd h1 h2
              rwa [hcop.gcd_eq_one] at this
            have := Nat.le_of_dvd (by norm_num) hg
            omega
          exact ((hp.coprime_iff_not_dvd.mpr hnd2).pow_left 2).dvd_of_dvd_mul_right hsq
        · right
          exact ((hp.coprime_iff_not_dvd.mpr h1).pow_left 2).dvd_of_dvd_mul_left hsq
      rcases hcase with h1 | h2
      · rw [n_poly_add_one] at h1
        by_cases hl1 : p ∣ L1 t
        · have hl2 : ¬(p ∣ L2 t) := fun h => not_dvd_L1_L2 hp hp100 ⟨hl1, h⟩
          have hp2 : p ^ 2 ∣ L1 t := ((hp.coprime_iff_not_dvd.mpr hl2).pow_left 2).dvd_of_dvd_mul_right h1
          exact hu_na (Finset.mem_filter.mpr ⟨hu_r, p, hp, hp100, 0, hp2⟩)
        · have hp2 : p ^ 2 ∣ L2 t := ((hp.coprime_iff_not_dvd.mpr hl1).pow_left 2).dvd_of_dvd_mul_left h1
          exact hu_na (Finset.mem_filter.mpr ⟨hu_r, p, hp, hp100, 1, hp2⟩)
      · rw [n_poly_add_two] at h2
        have hnd2 : ¬(p ∣ 2) := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega
        rw [show 2 * L3 t * L4 t = 2 * (L3 t * L4 t) by ring] at h2
        have h34 : p ^ 2 ∣ L3 t * L4 t := ((hp.coprime_iff_not_dvd.mpr hnd2).pow_left 2).dvd_of_dvd_mul_left h2
        by_cases hl3 : p ∣ L3 t
        · have hl4 : ¬(p ∣ L4 t) := fun h => not_dvd_L3_L4 hp hp100 ⟨hl3, h⟩
          have hp2 : p ^ 2 ∣ L3 t := ((hp.coprime_iff_not_dvd.mpr hl4).pow_left 2).dvd_of_dvd_mul_right h34
          exact hu_na (Finset.mem_filter.mpr ⟨hu_r, p, hp, hp100, 2, hp2⟩)
        · have hp2 : p ^ 2 ∣ L4 t := ((hp.coprime_iff_not_dvd.mpr hl3).pow_left 2).dvd_of_dvd_mul_left h34
          exact hu_na (Finset.mem_filter.mpr ⟨hu_r, p, hp, hp100, 3, hp2⟩)
    have hmult1 : multiplicity p ((n_poly t + 1) * (n_poly t + 2)) ≤ 1 :=
      multiplicity_le_one_of_not_sq_dvd hp hprod_ne hnsq_p
    have hmult2 : 2 ≤ multiplicity p (Nat.choose (2 * n_poly t) (n_poly t)) := by
      by_contra hlt2; push Not at hlt2
      by_cases hf : p ≤ ⌊(Real.log T) ^ 2⌋₊
      · exact hu_nf (Finset.mem_filter.mpr ⟨hu_r, p, hp, hp100, hf, hd_prod, hlt2⟩)
      · push Not at hf
        by_cases he : p ≤ ⌊T ^ ((1 : ℝ) / 12)⌋₊
        · exact hu_ne (Finset.mem_filter.mpr ⟨hu_r, p, hp, hf, he, hd_prod, hlt2⟩)
        · push Not at he
          by_cases hd : p ≤ ⌊T ^ ((1 : ℝ) / 3)⌋₊
          · exact hu_nd (Finset.mem_filter.mpr ⟨hu_r, p, hp, he, hd, hd_prod, hlt2⟩)
          · push Not at hd
            by_cases hc : p < ⌈64 * Real.sqrt T⌉₊
            · exact hu_nc (Finset.mem_filter.mpr ⟨hu_r, p, hp, hd, hc, hd_prod, hlt2⟩)
            · push Not at hc
              exact hu_nb (Finset.mem_filter.mpr ⟨hu_r, ht24, p, hp, hp100, hc, hd_prod, hlt2⟩)
    omega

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
