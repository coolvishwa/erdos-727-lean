import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Basic algebraic setup for Erdős Problem #727 (k = 2)

We use the quadratic family
  n_poly t = 264 * t ^ 2 + 178 * t + 12,
with exact factorizations
  n_poly t + 1 = (12 * t + 1) * (22 * t + 13) = L1 t * L2 t,
  n_poly t + 2 = 2 * (12 * t + 7) * (11 * t + 1) = 2 * L3 t * L4 t.
-/

namespace Erdos727

def n_poly (t : ℕ) : ℕ := 264 * t ^ 2 + 178 * t + 12

def L1 (t : ℕ) : ℕ := 12 * t + 1
def L2 (t : ℕ) : ℕ := 22 * t + 13
def L3 (t : ℕ) : ℕ := 12 * t + 7
def L4 (t : ℕ) : ℕ := 11 * t + 1

theorem n_poly_add_one (t : ℕ) : n_poly t + 1 = L1 t * L2 t := by
  unfold n_poly L1 L2; ring

theorem n_poly_add_two (t : ℕ) : n_poly t + 2 = 2 * L3 t * L4 t := by
  unfold n_poly L3 L4; ring

theorem coprime_n_poly_add_one_two (t : ℕ) :
    Nat.Coprime (n_poly t + 1) (n_poly t + 2) := by
  have h : n_poly t + 2 = (n_poly t + 1) + 1 := by omega
  rw [h]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

theorem not_dvd_L1_L2 {p t : ℕ} (hp : p.Prime) (hp100 : 100 < p) :
    ¬(p ∣ L1 t ∧ p ∣ L2 t) := by
  rintro ⟨h1, h2⟩
  have hid : 12 * L2 t = 22 * L1 t + 134 := by unfold L1 L2; ring
  have hd : p ∣ 134 := by
    have ha : p ∣ 12 * L2 t := dvd_mul_of_dvd_right h2 12
    have hb : p ∣ 22 * L1 t := dvd_mul_of_dvd_right h1 22
    rw [hid] at ha
    exact (Nat.dvd_add_right hb).mp ha
  have h134 : (134 : ℕ) = 2 * 67 := by norm_num
  rw [h134] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  · have := Nat.le_of_dvd (by norm_num) h; omega

theorem not_dvd_L3_L4 {p t : ℕ} (hp : p.Prime) (hp100 : 100 < p) :
    ¬(p ∣ L3 t ∧ p ∣ L4 t) := by
  rintro ⟨h3, h4⟩
  have hid : 11 * L3 t = 12 * L4 t + 65 := by unfold L3 L4; ring
  have hd : p ∣ 65 := by
    have ha : p ∣ 11 * L3 t := dvd_mul_of_dvd_right h3 11
    have hb : p ∣ 12 * L4 t := dvd_mul_of_dvd_right h4 12
    rw [hid] at ha
    exact (Nat.dvd_add_right hb).mp ha
  have h65 : (65 : ℕ) = 5 * 13 := by norm_num
  rw [h65] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  · have := Nat.le_of_dvd (by norm_num) h; omega

theorem n_poly_mod_16 {t : ℕ} (ht : 8 ∣ t) : n_poly t % 16 = 12 := by
  rcases ht with ⟨u, rfl⟩
  unfold n_poly
  have : 264 * (8 * u) ^ 2 + 178 * (8 * u) + 12 = 16 * (1056 * u ^ 2 + 89 * u) + 12 := by ring
  rw [this]; omega

theorem not_dvd_2_3_of_dvd_6 {t : ℕ} (ht : 6 ∣ t) :
    (¬(2 ∣ L1 t) ∧ ¬(2 ∣ L2 t) ∧ ¬(2 ∣ L3 t) ∧ ¬(2 ∣ L4 t)) ∧
    (¬(3 ∣ L1 t) ∧ ¬(3 ∣ L2 t) ∧ ¬(3 ∣ L3 t) ∧ ¬(3 ∣ L4 t)) := by
  unfold L1 L2 L3 L4; omega

/-- Small prime modulus Q = 24 * ∏_{p prime, 5 ≤ p ≤ 100} p. -/
def smallPrimes : Finset ℕ := (Finset.Icc 5 100).filter Nat.Prime

def Q_mod : ℕ := 24 * ∏ p ∈ smallPrimes, p

/-- For any prime q, at most 1 residue r < q makes a * r + b ≡ 0 (mod q) when q ∤ a. -/
private lemma card_roots_linear_le_one {q a b : ℕ} (hq : q.Prime) :
    ((Finset.range q).filter (fun r => q ∣ a * r + b)).card ≤ 1 ∨ q ∣ a := by
  by_cases ha : q ∣ a
  · exact Or.inr ha
  · left
    refine Finset.card_le_one.mpr ?_
    intro r1 hr1 r2 hr2
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have hd1 : q ∣ a * r1 + b := hr1.2
    have hd2 : q ∣ a * r2 + b := hr2.2
    have hdiff : q ∣ a * (r1 + (q - r2)) := by
      have : a * (r1 + (q - r2)) + (a * r2 + b) = (a * r1 + b) + a * q := by
        have hle : r2 ≤ q := le_of_lt hr2.1
        zify [hle]; ring
      have hsum : q ∣ (a * r1 + b) + a * q := dvd_add hd1 (dvd_mul_of_dvd_right (dvd_refl q) a)
      rw [← this] at hsum
      exact (Nat.dvd_add_left hd2).mp hsum
    have hqr : q ∣ r1 + (q - r2) := (hq.dvd_mul.mp hdiff).resolve_left ha
    have hlt1 : r1 < q := hr1.1
    have hlt2 : r2 < q := hr2.1
    rcases hqr with ⟨k, hk⟩
    have hk1 : k = 1 := by
      by_cases h0 : k = 0
      · simp [h0] at hk; omega
      · by_cases h1 : k = 1
        · exact h1
        · have : 2 ≤ k := by omega
          have := Nat.mul_le_mul_left q this
          omega
    rw [hk1, mul_one] at hk
    omega

private lemma card_roots_linear_avoid {q a b : ℕ} (hq : q.Prime) (h : ¬(q ∣ a ∧ q ∣ b)) :
    ((Finset.range q).filter (fun r => q ∣ a * r + b)).card ≤ 1 := by
  rcases card_roots_linear_le_one (a := a) (b := b) hq with hle | ha
  · exact hle
  · have hb : ¬(q ∣ b) := fun hb => h ⟨ha, hb⟩
    have hempty : ((Finset.range q).filter (fun r => q ∣ a * r + b)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hdvd
      exact hb ((Nat.dvd_add_right (dvd_mul_of_dvd_left ha r)).mp hdvd)
    simp [hempty]

/-- Every prime q ≥ 5 has a residue r < q avoiding all four linear forms L1..L4. -/
lemma exists_good_res_mod_prime {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ∃ r < q, ¬(q ∣ L1 r) ∧ ¬(q ∣ L2 r) ∧ ¬(q ∣ L3 r) ∧ ¬(q ∣ L4 r) := by
  let S1 := (Finset.range q).filter (fun r => q ∣ L1 r)
  let S2 := (Finset.range q).filter (fun r => q ∣ L2 r)
  let S3 := (Finset.range q).filter (fun r => q ∣ L3 r)
  let S4 := (Finset.range q).filter (fun r => q ∣ L4 r)
  have h1 : S1.card ≤ 1 := card_roots_linear_avoid hq (by
    intro ⟨_, hb⟩; have := Nat.le_of_dvd (by norm_num) hb; omega)
  have h2 : S2.card ≤ 1 := card_roots_linear_avoid hq (by
    intro ⟨ha, hb⟩
    have h13 : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp hb
    subst h13; norm_num at ha)
  have h3 : S3.card ≤ 1 := card_roots_linear_avoid hq (by
    intro ⟨ha, hb⟩
    have h7 : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp hb
    subst h7; norm_num at ha)
  have h4 : S4.card ≤ 1 := card_roots_linear_avoid hq (by
    intro ⟨_, hb⟩; have := Nat.le_of_dvd (by norm_num) hb; omega)
  have hU : (S1 ∪ S2 ∪ S3 ∪ S4).card ≤ 4 := by
    calc (S1 ∪ S2 ∪ S3 ∪ S4).card
        ≤ (S1 ∪ S2 ∪ S3).card + S4.card := Finset.card_union_le _ _
      _ ≤ (S1 ∪ S2).card + S3.card + S4.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ S1.card + S2.card + S3.card + S4.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + 1 + 1 + 1 := by omega
      _ = 4 := by norm_num
  have hlt : (S1 ∪ S2 ∪ S3 ∪ S4).card < (Finset.range q).card := by
    rw [Finset.card_range]; omega
  obtain ⟨r, hr_mem, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨r, Finset.mem_range.mp hr_mem, ?_, ?_, ?_, ?_⟩
  · intro hd; exact hr_not (by simp [S1, hr_mem, hd])
  · intro hd; exact hr_not (by simp [S2, hr_mem, hd])
  · intro hd; exact hr_not (by simp [S3, hr_mem, hd])
  · intro hd; exact hr_not (by simp [S4, hr_mem, hd])

private lemma dvd_linear_of_modEq {q a b t r : ℕ} (h : t ≡ r [MOD q]) :
    q ∣ a * t + b ↔ q ∣ a * r + b := by
  have hm : (a * t + b) % q = (a * r + b) % q :=
    Nat.ModEq.add_right b (Nat.ModEq.mul_left a h)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hm]

/-- Existence of t0 avoiding all primes p ≤ 100 on L1..L4 and satisfying 24 ∣ t0. -/
theorem exists_t0 : ∃ t0 : ℕ, 24 ∣ t0 ∧
    ∀ p, p.Prime → p ≤ 100 →
      ¬(p ∣ L1 t0) ∧ ¬(p ∣ L2 t0) ∧ ¬(p ∣ L3 t0) ∧ ¬(p ∣ L4 t0) := by
  have h_ind : ∀ s : Finset ℕ, s ⊆ smallPrimes →
      ∃ t0 : ℕ, 24 ∣ t0 ∧
        ∀ p ∈ s, ¬(p ∣ L1 t0) ∧ ¬(p ∣ L2 t0) ∧ ¬(p ∣ L3 t0) ∧ ¬(p ∣ L4 t0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, dvd_zero 24, by simp⟩
    | @insert q s hq_not ih =>
      intro hsub
      have hq_mem : q ∈ smallPrimes := hsub (Finset.mem_insert_self q s)
      have hs_sub : s ⊆ smallPrimes := (Finset.subset_insert q s).trans hsub
      obtain ⟨t1, ht1_24, ht1_s⟩ := ih hs_sub
      simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc] at hq_mem
      have hq_prime : q.Prime := hq_mem.2
      have hq5 : 5 ≤ q := hq_mem.1.1
      obtain ⟨r, _, hr1, hr2, hr3, hr4⟩ := exists_good_res_mod_prime hq_prime hq5
      let M : ℕ := 24 * ∏ p ∈ s, p
      have hcop : Nat.Coprime q M := by
        refine Nat.Coprime.mul_right ?_ ?_
        · refine (hq_prime.coprime_iff_not_dvd).mpr ?_
          intro hd
          have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
          rw [h24] at hd
          rcases hq_prime.dvd_mul.mp hd with h2 | h3
          · have h2' : q ∣ 2 := hq_prime.dvd_of_dvd_pow h2
            have := Nat.le_of_dvd (by norm_num) h2'; omega
          · have := Nat.le_of_dvd (by norm_num) h3; omega
        · refine Nat.coprime_prod_right_iff.mpr ?_
          intro p hp
          have hp_mem : p ∈ smallPrimes := hs_sub hp
          simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc] at hp_mem
          exact (Nat.coprime_primes hq_prime hp_mem.2).mpr (fun heq => hq_not (heq ▸ hp))
      let k := Nat.chineseRemainder hcop r t1
      refine ⟨k.val, ?_, ?_⟩
      · have hkM : k.val ≡ t1 [MOD M] := k.property.2
        have h24M : 24 ∣ M := dvd_mul_right 24 _
        have hmod : k.val ≡ t1 [MOD 24] := hkM.of_dvd h24M
        exact (Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr ht1_24)))
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hps
        · have hkq : k.val ≡ r [MOD p] := k.property.1
          exact ⟨fun h => hr1 ((dvd_linear_of_modEq hkq).mp h),
                 fun h => hr2 ((dvd_linear_of_modEq hkq).mp h),
                 fun h => hr3 ((dvd_linear_of_modEq hkq).mp h),
                 fun h => hr4 ((dvd_linear_of_modEq hkq).mp h)⟩
        · have hpM : p ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hps) 24
          have hkp : k.val ≡ t1 [MOD p] := k.property.2.of_dvd hpM
          have ht := ht1_s p hps
          exact ⟨fun h => ht.1 ((dvd_linear_of_modEq hkp).mp h),
                 fun h => ht.2.1 ((dvd_linear_of_modEq hkp).mp h),
                 fun h => ht.2.2.1 ((dvd_linear_of_modEq hkp).mp h),
                 fun h => ht.2.2.2 ((dvd_linear_of_modEq hkp).mp h)⟩
  obtain ⟨t0, ht0_24, ht0_s⟩ := h_ind smallPrimes (Finset.Subset.refl _)
  refine ⟨t0, ht0_24, ?_⟩
  intro p hp hp100
  by_cases h5 : 5 ≤ p
  · exact ht0_s p (by simp [smallPrimes, hp, h5, hp100])
  · have h6 : 6 ∣ t0 := dvd_trans (by norm_num : 6 ∣ 24) ht0_24
    have h23 := not_dvd_2_3_of_dvd_6 h6
    have hp23 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h3 : p = 3
        · exact Or.inr h3
        · exfalso
          have h4 : p = 4 := by omega
          subst h4
          exact (by norm_num : ¬Nat.Prime 4) hp
    rcases hp23 with rfl | rfl
    · exact h23.1
    · exact h23.2

/-- Elementary helper: `p ^ k ∣ a ↔ k ≤ multiplicity p a` for prime `p` and `a ≠ 0`. -/
private lemma pow_dvd_iff_le_mult {p a k : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    p ^ k ∣ a ↔ k ≤ multiplicity p a := by
  have hfin : FiniteMultiplicity p a := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.pos_of_ne_zero ha⟩
  rw [multiplicity_eq_emultiplicity ha, ← ENat.coe_le_coe]
  rw [ENat.coe_toNat (ne_top_iff_finite.mpr hfin)]
  exact pow_dvd_iff_le_emultiplicity

/-- Elementary characterization of divisibility via `multiplicity` (no extra imports). -/
private lemma dvd_iff_forall_prime_multiplicity_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ↔ ∀ p, p.Prime → p ∣ a → multiplicity p a ≤ multiplicity p b := by
  constructor
  · intro h p hp _
    have : Fact p.Prime := ⟨hp⟩
    rcases h with ⟨c, rfl⟩
    have hc : c ≠ 0 := right_ne_zero_of_mul hb
    rw [Nat.multiplicity_mul ha hc]
    exact Nat.le_add_right _ _
  · induction a using Nat.strongRecOn generalizing b with
    | ind a ih =>
      intro h
      by_cases ha1 : a = 1
      · simp [ha1]
      · obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
        have : Fact p.Prime := ⟨hp⟩
        have hmul_le : multiplicity p a ≤ multiplicity p b := h p hp hpa
        have hpos : 0 < multiplicity p a := by
          have : 1 ≤ multiplicity p a := (pow_dvd_iff_le_mult hp ha).mp (by simpa using hpa)
          omega
        let k := multiplicity p a
        have hk_dvd_a : p ^ k ∣ a := (pow_dvd_iff_le_mult hp ha).mpr le_rfl
        have hk_dvd_b : p ^ k ∣ b := (pow_dvd_iff_le_mult hp hb).mpr hmul_le
        rcases hk_dvd_a with ⟨a', ha'⟩
        rcases hk_dvd_b with ⟨b', hb'⟩
        have ha'_ne : a' ≠ 0 := right_ne_zero_of_mul (ha' ▸ ha)
        have hb'_ne : b' ≠ 0 := right_ne_zero_of_mul (hb' ▸ hb)
        have ha'_lt : a' < a := by
          have hpk : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          have := Nat.mul_lt_mul_of_pos_right hpk (Nat.pos_of_ne_zero ha'_ne)
          omega
        have hsub : ∀ q, q.Prime → q ∣ a' → multiplicity q a' ≤ multiplicity q b' := by
          intro q hq hqa'
          have : Fact q.Prime := ⟨hq⟩
          have hqp : q ≠ p := by
            intro heq
            subst heq
            have hd : q ^ (k + 1) ∣ a := by
              rw [ha', pow_succ]
              exact mul_dvd_mul_left (q ^ k) hqa'
            have hle : k + 1 ≤ multiplicity q a := (pow_dvd_iff_le_mult hq ha).mp hd
            omega
          have hqa : q ∣ a := ha' ▸ dvd_mul_of_dvd_right hqa' (p ^ k)
          have hle := h q hq hqa
          have hqpk : multiplicity q (p ^ k) = 0 := by
            have hnd : ¬(q ^ 1 ∣ p ^ k) := by
              rw [pow_one]
              exact fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))
            have := (pow_dvd_iff_le_mult hq (pow_ne_zero k hp.ne_zero)).not.mp hnd
            omega
          have hm_a : multiplicity q a = multiplicity q a' := by
            rw [ha', Nat.multiplicity_mul (pow_ne_zero k hp.ne_zero) ha'_ne, hqpk, zero_add]
          have hm_b : multiplicity q b = multiplicity q b' := by
            rw [hb', Nat.multiplicity_mul (pow_ne_zero k hp.ne_zero) hb'_ne, hqpk, zero_add]
          rwa [hm_a, hm_b] at hle
        have h_dvd' : a' ∣ b' := ih a' ha'_lt ha'_ne hb'_ne hsub
        rw [ha', hb']
        exact mul_dvd_mul_left (p ^ k) h_dvd'

/-- Exact equivalence between `((n+2)!)^2 ∣ (2n)!` and `multiplicity` of `choose (2n) n`. -/
theorem divisibility_iff_multiplicity (n : ℕ) :
    ((n + 2).factorial) ^ 2 ∣ (2 * n).factorial ↔
    ∀ p, p.Prime → p ∣ (n + 1) * (n + 2) →
      2 * multiplicity p ((n + 1) * (n + 2)) ≤ multiplicity p (Nat.choose (2 * n) n) := by
  have hfact_2n : (2 * n).factorial = Nat.choose (2 * n) n * (n.factorial) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith [sq n.factorial]
  have hfact_n2 : (n + 2).factorial = (n + 1) * (n + 2) * n.factorial := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]; ring
  have hpos_nf : 0 < (n.factorial) ^ 2 := pow_pos (Nat.factorial_pos n) 2
  have hstep1 : ((n + 2).factorial) ^ 2 ∣ (2 * n).factorial ↔
      ((n + 1) * (n + 2)) ^ 2 ∣ Nat.choose (2 * n) n := by
    rw [hfact_n2, hfact_2n, mul_pow]
    exact mul_dvd_mul_iff_right (ne_of_gt hpos_nf)
  rw [hstep1]
  have ha_ne : ((n + 1) * (n + 2)) ^ 2 ≠ 0 := by positivity
  have hb_ne : Nat.choose (2 * n) n ≠ 0 := ne_of_gt (Nat.choose_pos (by omega))
  rw [dvd_iff_forall_prime_multiplicity_le ha_ne hb_ne]
  constructor
  · intro h p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    have hd_sq : p ∣ ((n + 1) * (n + 2)) ^ 2 := dvd_pow hdvd (by norm_num)
    have hle := h p hp hd_sq
    rw [Nat.multiplicity_pow] at hle
    exact hle
  · intro h p hp hd_sq
    have : Fact p.Prime := ⟨hp⟩
    have hdvd : p ∣ (n + 1) * (n + 2) := hp.dvd_of_dvd_pow hd_sq
    rw [Nat.multiplicity_pow]
    exact h p hp hdvd

/-- Kummer lower bound: the cardinality of `{i ∈ [1, m] | p^i ≤ 2*(n % p^i)}`
    bounds `multiplicity p (choose (2n) n)`. -/
theorem multiplicity_choose_ge_card {n p m : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 m).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card ≤
    multiplicity p (Nat.choose (2 * n) n) := by
  have : Fact p.Prime := ⟨hp⟩
  let b : ℕ := max (m + 1) (Nat.log p (n + n) + 1)
  have hnb : Nat.log p (n + n) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hk := multiplicity_choose' (p := p) (n := n) (k := n) (b := b) hnb
  have h2n : n + n = 2 * n := by omega
  rw [h2n] at hk
  rw [hk]
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
  refine ⟨⟨hi.1.1, lt_of_le_of_lt hi.1.2 (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _))⟩, ?_⟩
  omega

/-- Small prime p = 2 carries condition: 8 ∣ t implies 2 ≤ multiplicity 2 (choose (2 * n_poly t) (n_poly t)). -/
theorem multiplicity_2_ge_two {t : ℕ} (ht : 8 ∣ t) :
    2 ≤ multiplicity 2 (Nat.choose (2 * n_poly t) (n_poly t)) := by
  have h16 : n_poly t % 16 = 12 := n_poly_mod_16 ht
  have hcard := multiplicity_choose_ge_card (n := n_poly t) (p := 2) (m := 4) Nat.prime_two
  have hsub : ({3, 4} : Finset ℕ) ⊆ (Finset.Icc 1 4).filter (fun i => 2 ^ i ≤ 2 * (n_poly t % 2 ^ i)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rcases hi with rfl | rfl <;> omega
  calc 2 = ({3, 4} : Finset ℕ).card := by decide
    _ ≤ ((Finset.Icc 1 4).filter (fun i => 2 ^ i ≤ 2 * (n_poly t % 2 ^ i))).card :=
        Finset.card_le_card hsub
    _ ≤ multiplicity 2 (Nat.choose (2 * n_poly t) (n_poly t)) := hcard

end Erdos727
