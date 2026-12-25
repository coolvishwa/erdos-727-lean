import Erdos727.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Large-Prime Lemma for Erdős Problem #727 (k = 2)

For `n = n_poly t = 264 t^2 + 178 t + 12`, `t ≥ 24`, `24 ∣ t`, and prime `p > 100`
with `p^2 ≥ 4096 * t`:
- If `p ∣ L1 t` or `p ∣ L3 t` (Type A), then `2 ≤ multiplicity p (Nat.choose (2 * n) n)`.
- If `p ∣ L2 t` or `p ∣ L4 t` (Type B) and `p % 11 ≠ 1` and `p % 11 ≠ 10`,
  then `2 ≤ multiplicity p (Nat.choose (2 * n) n)`.
-/

namespace Erdos727

/-- Two-term Kummer lower bound: if `p ≤ 2 * (n % p)` and `p^2 ≤ 2 * (n % p^2)`,
    then `2 ≤ multiplicity p (choose (2n) n)`. -/
lemma multiplicity_choose_ge_two {n p : ℕ} (hp : p.Prime)
    (h1 : p ≤ 2 * (n % p)) (h2 : p ^ 2 ≤ 2 * (n % p ^ 2)) :
    2 ≤ multiplicity p (Nat.choose (2 * n) n) := by
  have hcard := multiplicity_choose_ge_card (n := n) (p := p) (m := 2) hp
  have hsub : ({1, 2} : Finset ℕ) ⊆ (Finset.Icc 1 2).filter (fun i => p ^ i ≤ 2 * (n % p ^ i)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rcases hi with rfl | rfl
    · exact ⟨by norm_num, by simpa using h1⟩
    · exact ⟨by norm_num, h2⟩
  calc 2 = ({1, 2} : Finset ℕ).card := by decide
    _ ≤ ((Finset.Icc 1 2).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card :=
        Finset.card_le_card hsub
    _ ≤ multiplicity p (Nat.choose (2 * n) n) := hcard

/-- Sufficient condition in `ℤ` for `m ≤ 2 * (n % m)`:
    there exists `q : ℤ` with `(2q + 1) * a2 * m ≤ 2 * a2 * n < (2q + 2) * a2 * m`. -/
lemma mod_ge_half_of_int_bounds {n m a2 : ℕ} (hm : 0 < m) (ha2 : 0 < a2)
    {q : ℤ}
    (hlo : (2 * q + 1) * (a2 : ℤ) * (m : ℤ) ≤ 2 * (a2 : ℤ) * (n : ℤ))
    (hhi : 2 * (a2 : ℤ) * (n : ℤ) < (2 * q + 2) * (a2 : ℤ) * (m : ℤ)) :
    m ≤ 2 * (n % m) := by
  have hpos : (0 : ℤ) < (a2 : ℤ) * (m : ℤ) := by positivity
  have hlo' : (2 * q + 1) * (m : ℤ) ≤ 2 * (n : ℤ) := by nlinarith
  have hhi' : 2 * (n : ℤ) < (2 * q + 2) * (m : ℤ) := by nlinarith
  have hq_nn : 0 ≤ q := by nlinarith
  lift q to ℕ using hq_nn
  have hlo_n : (2 * q + 1) * m ≤ 2 * n := by exact_mod_cast hlo'
  have hhi_n : 2 * n < (2 * q + 2) * m := by exact_mod_cast hhi'
  have hdiv_n : q ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by nlinarith)
  have hdiv_lt : n / m < q + 1 := (Nat.div_lt_iff_lt_mul hm).mpr (by nlinarith)
  have hndiv : n / m = q := by omega
  have hdm := Nat.div_add_mod n m
  rw [hndiv] at hdm
  nlinarith

/-- First carry condition: for `p > 100` prime and `p ∣ n_poly t + j` (`j = 1` or `2`),
    `p ≤ 2 * (n_poly t % p)`. -/
lemma first_carry_cond {p t j : ℕ} (hp : p.Prime) (hp100 : 100 < p)
    (hj : j = 1 ∨ j = 2) (hdvd : p ∣ n_poly t + j) :
    p ≤ 2 * (n_poly t % p) := by
  have hmod : (n_poly t + j) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hnmod : n_poly t % p = p - j := by
    have hlt : n_poly t % p < p := Nat.mod_lt _ hp.pos
    have hadd : (n_poly t % p + j) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hmod
    by_cases h0 : n_poly t % p + j < p
    · rw [Nat.mod_eq_of_lt h0] at hadd; rcases hj with rfl | rfl <;> omega
    · have hsub : n_poly t % p + j - p < p := by rcases hj with rfl | rfl <;> omega
      have hwrap : (n_poly t % p + j) % p = n_poly t % p + j - p := by
        have hsplit : n_poly t % p + j = p + (n_poly t % p + j - p) := by omega
        conv_lhs => rw [hsplit]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
      rw [hwrap] at hadd; omega
  rcases hj with rfl | rfl <;> omega

-- Exact integer identities: a_i^2 * n_poly t = 264 * L_i(t)^2 + D_i * L_i(t) - j_i * a_i^2.

private lemma id_L1 (t : ℕ) :
    (144 : ℤ) * (n_poly t : ℤ) = 264 * (L1 t : ℤ) ^ 2 + 1608 * (L1 t : ℤ) - 144 := by
  unfold n_poly L1; push_cast; ring

private lemma id_L2 (t : ℕ) :
    (484 : ℤ) * (n_poly t : ℤ) = 264 * (L2 t : ℤ) ^ 2 - 2948 * (L2 t : ℤ) - 484 := by
  unfold n_poly L2; push_cast; ring

private lemma id_L3 (t : ℕ) :
    (144 : ℤ) * (n_poly t : ℤ) = 264 * (L3 t : ℤ) ^ 2 - 1560 * (L3 t : ℤ) - 288 := by
  unfold n_poly L3; push_cast; ring

private lemma id_L4 (t : ℕ) :
    (121 : ℤ) * (n_poly t : ℤ) = 264 * (L4 t : ℤ) ^ 2 + 1430 * (L4 t : ℤ) - 242 := by
  unfold n_poly L4; push_cast; ring

private lemma sq_mod_6_of_coprime {d : ℕ} (h2 : ¬(2 ∣ d)) (h3 : ¬(3 ∣ d)) : d ^ 2 % 6 = 1 := by
  have hd : d % 6 = 1 ∨ d % 6 = 5 := by omega
  rcases hd with h | h <;> simp [sq, Nat.mul_mod, h]

private lemma mod_144_typeA {d : ℕ} (h2 : ¬(2 ∣ d)) (h3 : ¬(3 ∣ d)) :
    (264 * d ^ 2) % 144 = 120 := by
  have h6 : d ^ 2 % 6 = 1 := sq_mod_6_of_coprime h2 h3
  have : (264 * d ^ 2) % 144 = 24 * ((11 * d ^ 2) % 6) := by
    have heq : 264 * d ^ 2 = 24 * (11 * d ^ 2) := by ring
    rw [heq, show (144 : ℕ) = 24 * 6 by norm_num, Nat.mul_mod_mul_left]
  rw [this, Nat.mul_mod, h6]

private lemma mod_11_L2 {t d p : ℕ} (heq : L2 t = d * p) (_hp11_0 : p % 11 ≠ 0)
    (hp11_1 : p % 11 ≠ 1) (hp11_10 : p % 11 ≠ 10) :
    (6 * d ^ 2) % 11 = 6 ∨ (6 * d ^ 2) % 11 = 7 ∨
    (6 * d ^ 2) % 11 = 8 ∨ (6 * d ^ 2) % 11 = 10 := by
  have hdp : (d * p) % 11 = 2 := by rw [← heq]; unfold L2; omega
  have hd_val : (d % 11) = 2 ∨ (d % 11) = 9 → False := by
    rintro (h | h)
    · have : (d * p) % 11 = (2 * (p % 11)) % 11 := by rw [Nat.mul_mod, h]
      rw [hdp] at this; omega
    · have : (d * p) % 11 = (9 * (p % 11)) % 11 := by rw [Nat.mul_mod, h]
      rw [hdp] at this; omega
  have hdm : d % 11 = 1 ∨ d % 11 = 3 ∨ d % 11 = 4 ∨ d % 11 = 5 ∨
             d % 11 = 6 ∨ d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 10 := by
    by_contra hc
    have h029 : d % 11 = 0 ∨ d % 11 = 2 ∨ d % 11 = 9 := by omega
    rcases h029 with h | h | h
    · have : (d * p) % 11 = 0 := by rw [Nat.mul_mod, h]; simp
      omega
    · exact hd_val (Or.inl h)
    · exact hd_val (Or.inr h)
  rcases hdm with h | h | h | h | h | h | h | h <;>
    simp [Nat.mul_mod, sq, h]

private lemma mod_484_eq (d : ℕ) : (264 * d ^ 2) % 484 = 44 * ((6 * d ^ 2) % 11) := by
  have heq : 264 * d ^ 2 = 44 * (6 * d ^ 2) := by ring
  rw [heq, show (484 : ℕ) = 44 * 11 by norm_num, Nat.mul_mod_mul_left]

private lemma mod_11_L4 {t d p : ℕ} (heq : L4 t = d * p) (_hp11_0 : p % 11 ≠ 0)
    (hp11_1 : p % 11 ≠ 1) (hp11_10 : p % 11 ≠ 10) :
    (2 * d ^ 2) % 11 = 6 ∨ (2 * d ^ 2) % 11 = 7 ∨
    (2 * d ^ 2) % 11 = 8 ∨ (2 * d ^ 2) % 11 = 10 := by
  have hdp : (d * p) % 11 = 1 := by rw [← heq]; unfold L4; omega
  have hd_val : (d % 11) = 1 ∨ (d % 11) = 10 → False := by
    rintro (h | h)
    · have : (d * p) % 11 = p % 11 := by rw [Nat.mul_mod, h]; simp
      rw [hdp] at this; omega
    · have : (d * p) % 11 = (10 * (p % 11)) % 11 := by rw [Nat.mul_mod, h]
      rw [hdp] at this; omega
  have hdm : d % 11 = 2 ∨ d % 11 = 3 ∨ d % 11 = 4 ∨ d % 11 = 5 ∨
             d % 11 = 6 ∨ d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 9 := by
    by_contra hc
    have h0110 : d % 11 = 0 ∨ d % 11 = 1 ∨ d % 11 = 10 := by omega
    rcases h0110 with h | h | h
    · have : (d * p) % 11 = 0 := by rw [Nat.mul_mod, h]; simp
      omega
    · exact hd_val (Or.inl h)
    · exact hd_val (Or.inr h)
  rcases hdm with h | h | h | h | h | h | h | h <;>
    simp [Nat.mul_mod, sq, h]

private lemma mod_121_eq (d : ℕ) : (264 * d ^ 2) % 121 = 11 * ((2 * d ^ 2) % 11) := by
  rw [show 264 * d ^ 2 = 11 * (24 * d ^ 2) by ring,
      show (121 : ℕ) = 11 * 11 by norm_num, Nat.mul_mod_mul_left]
  congr 1
  rw [Nat.mul_mod, show (24 : ℕ) % 11 = 2 by norm_num, Nat.mul_mod_mod]

/-- Large-Prime Lemma for Type A form `L1 t = 12 * t + 1`. -/
theorem large_prime_L1 {t p : ℕ} (ht : 24 ≤ t) (ht6 : 6 ∣ t) (hp : p.Prime) (hp100 : 100 < p)
    (hp_big : 4096 * t ≤ p ^ 2) (hdvd : p ∣ L1 t) :
    2 ≤ multiplicity p (Nat.choose (2 * n_poly t) (n_poly t)) := by
  have h1 : p ≤ 2 * (n_poly t % p) :=
    first_carry_cond hp hp100 (Or.inl rfl) (by rw [n_poly_add_one]; exact dvd_mul_of_dvd_left hdvd _)
  rcases hdvd with ⟨d, hd_eq⟩
  have h23 := not_dvd_2_3_of_dvd_6 ht6
  have hd2 : ¬(2 ∣ d) := fun h => h23.1.1 (hd_eq ▸ dvd_mul_of_dvd_right h p)
  have hd3 : ¬(3 ∣ d) := fun h => h23.2.1 (hd_eq ▸ dvd_mul_of_dvd_right h p)
  have hmod : (264 * d ^ 2) % 144 = 120 := mod_144_typeA hd2 hd3
  let q : ℕ := (264 * d ^ 2) / 144
  have hqeq : (264 : ℤ) * (d : ℤ) ^ 2 = 144 * (q : ℤ) + 120 := by
    have := Nat.div_add_mod (264 * d ^ 2) 144
    rw [hmod] at this
    exact_mod_cast this.symm
  have hid := id_L1 t
  rw [hd_eq] at hid
  have hL1_eq : L1 t = d * p := by linarith [hd_eq]
  have hL1_le : (d : ℤ) * (p : ℤ) ≤ 12 * (t : ℤ) + 1 := by
    have : d * p = 12 * t + 1 := hL1_eq.symm
    exact_mod_cast this.le
  have h2n : 2 * (144 : ℤ) * (n_poly t : ℤ) =
      2 * (q : ℤ) * 144 * (p : ℤ) ^ 2 + 240 * (p : ℤ) ^ 2 + 3216 * ((d : ℤ) * (p : ℤ)) - 288 := by
    push_cast at hid
    linear_combination 2 * hid + 2 * (p : ℤ) ^ 2 * hqeq
  have hp_sq : (4096 : ℤ) * (t : ℤ) ≤ (p : ℤ) ^ 2 := by exact_mod_cast hp_big
  have ht_z : (24 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hd_pos : (0 : ℤ) ≤ (d : ℤ) * (p : ℤ) := by positivity
  refine multiplicity_choose_ge_two hp h1 ?_
  refine mod_ge_half_of_int_bounds (a2 := 144) (pow_pos hp.pos 2) (by norm_num) (q := q) ?_ ?_ <;>
    (push_cast; nlinarith)

/-- Large-Prime Lemma for Type A form `L3 t = 12 * t + 7`. -/
theorem large_prime_L3 {t p : ℕ} (ht : 24 ≤ t) (ht6 : 6 ∣ t) (hp : p.Prime) (hp100 : 100 < p)
    (hp_big : 4096 * t ≤ p ^ 2) (hdvd : p ∣ L3 t) :
    2 ≤ multiplicity p (Nat.choose (2 * n_poly t) (n_poly t)) := by
  have h1 : p ≤ 2 * (n_poly t % p) :=
    first_carry_cond hp hp100 (Or.inr rfl)
      (by rw [n_poly_add_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd 2) _)
  rcases hdvd with ⟨d, hd_eq⟩
  have h23 := not_dvd_2_3_of_dvd_6 ht6
  have hd2 : ¬(2 ∣ d) := fun h => h23.1.2.2.1 (hd_eq ▸ dvd_mul_of_dvd_right h p)
  have hd3 : ¬(3 ∣ d) := fun h => h23.2.2.2.1 (hd_eq ▸ dvd_mul_of_dvd_right h p)
  have hmod : (264 * d ^ 2) % 144 = 120 := mod_144_typeA hd2 hd3
  let q : ℕ := (264 * d ^ 2) / 144
  have hqeq : (264 : ℤ) * (d : ℤ) ^ 2 = 144 * (q : ℤ) + 120 := by
    have := Nat.div_add_mod (264 * d ^ 2) 144
    rw [hmod] at this
    exact_mod_cast this.symm
  have hid := id_L3 t
  rw [hd_eq] at hid
  have hL3_eq : L3 t = d * p := by linarith [hd_eq]
  have hL3_le : (d : ℤ) * (p : ℤ) ≤ 12 * (t : ℤ) + 7 := by
    have : d * p = 12 * t + 7 := hL3_eq.symm
    exact_mod_cast this.le
  have h2n : 2 * (144 : ℤ) * (n_poly t : ℤ) =
      2 * (q : ℤ) * 144 * (p : ℤ) ^ 2 + 240 * (p : ℤ) ^ 2 - 3120 * ((d : ℤ) * (p : ℤ)) - 576 := by
    push_cast at hid
    linear_combination 2 * hid + 2 * (p : ℤ) ^ 2 * hqeq
  have hp_sq : (4096 : ℤ) * (t : ℤ) ≤ (p : ℤ) ^ 2 := by exact_mod_cast hp_big
  have ht_z : (24 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hd_pos : (0 : ℤ) ≤ (d : ℤ) * (p : ℤ) := by positivity
  refine multiplicity_choose_ge_two hp h1 ?_
  refine mod_ge_half_of_int_bounds (a2 := 144) (pow_pos hp.pos 2) (by norm_num) (q := q) ?_ ?_ <;>
    (push_cast; nlinarith)

/-- Large-Prime Lemma for Type B form `L2 t = 22 * t + 13`. -/
theorem large_prime_L2 {t p : ℕ} (ht : 24 ≤ t) (hp : p.Prime) (hp100 : 100 < p)
    (hp_big : 4096 * t ≤ p ^ 2) (hp11_1 : p % 11 ≠ 1) (hp11_10 : p % 11 ≠ 10)
    (hdvd : p ∣ L2 t) :
    2 ≤ multiplicity p (Nat.choose (2 * n_poly t) (n_poly t)) := by
  have h1 : p ≤ 2 * (n_poly t % p) :=
    first_carry_cond hp hp100 (Or.inl rfl) (by rw [n_poly_add_one]; exact dvd_mul_of_dvd_right hdvd _)
  have hp11_0 : p % 11 ≠ 0 := by
    intro h0
    have : 11 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp this
    omega
  rcases hdvd with ⟨d, hd_eq⟩
  have hL2_eq : L2 t = d * p := by linarith [hd_eq]
  have h11 := mod_11_L2 hL2_eq hp11_0 hp11_1 hp11_10
  have hmod_lo : 264 ≤ (264 * d ^ 2) % 484 := by
    rw [mod_484_eq]; rcases h11 with h | h | h | h <;> omega
  have hmod_hi : (264 * d ^ 2) % 484 ≤ 440 := by
    rw [mod_484_eq]; rcases h11 with h | h | h | h <;> omega
  let q : ℕ := (264 * d ^ 2) / 484
  let s : ℕ := (264 * d ^ 2) % 484
  have hqeq : (264 : ℤ) * (d : ℤ) ^ 2 = 484 * (q : ℤ) + (s : ℤ) := by
    have := Nat.div_add_mod (264 * d ^ 2) 484
    exact_mod_cast this.symm
  have hs_lo : (264 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hmod_lo
  have hs_hi : (s : ℤ) ≤ 440 := by exact_mod_cast hmod_hi
  have hid := id_L2 t
  rw [hd_eq] at hid
  have hL2_le : (d : ℤ) * (p : ℤ) ≤ 22 * (t : ℤ) + 13 := by
    have : d * p = 22 * t + 13 := hL2_eq.symm
    exact_mod_cast this.le
  have h2n : 2 * (484 : ℤ) * (n_poly t : ℤ) =
      2 * (q : ℤ) * 484 * (p : ℤ) ^ 2 + 2 * (s : ℤ) * (p : ℤ) ^ 2 -
      5896 * ((d : ℤ) * (p : ℤ)) - 968 := by
    push_cast at hid
    linear_combination 2 * hid + 2 * (p : ℤ) ^ 2 * hqeq
  have hp_sq : (4096 : ℤ) * (t : ℤ) ≤ (p : ℤ) ^ 2 := by exact_mod_cast hp_big
  have ht_z : (24 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hd_pos : (0 : ℤ) ≤ (d : ℤ) * (p : ℤ) := by positivity
  refine multiplicity_choose_ge_two hp h1 ?_
  refine mod_ge_half_of_int_bounds (a2 := 484) (pow_pos hp.pos 2) (by norm_num) (q := q) ?_ ?_ <;>
    (push_cast; nlinarith)

/-- Large-Prime Lemma for Type B form `L4 t = 11 * t + 1`. -/
theorem large_prime_L4 {t p : ℕ} (ht : 24 ≤ t) (hp : p.Prime) (hp100 : 100 < p)
    (hp_big : 4096 * t ≤ p ^ 2) (hp11_1 : p % 11 ≠ 1) (hp11_10 : p % 11 ≠ 10)
    (hdvd : p ∣ L4 t) :
    2 ≤ multiplicity p (Nat.choose (2 * n_poly t) (n_poly t)) := by
  have h1 : p ≤ 2 * (n_poly t % p) :=
    first_carry_cond hp hp100 (Or.inr rfl)
      (by rw [n_poly_add_two]; exact dvd_mul_of_dvd_right hdvd _)
  have hp11_0 : p % 11 ≠ 0 := by
    intro h0
    have : 11 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp this
    omega
  rcases hdvd with ⟨d, hd_eq⟩
  have hL4_eq : L4 t = d * p := by linarith [hd_eq]
  have h11 := mod_11_L4 hL4_eq hp11_0 hp11_1 hp11_10
  have hmod_lo : 66 ≤ (264 * d ^ 2) % 121 := by
    rw [mod_121_eq]; rcases h11 with h | h | h | h <;> omega
  have hmod_hi : (264 * d ^ 2) % 121 ≤ 110 := by
    rw [mod_121_eq]; rcases h11 with h | h | h | h <;> omega
  let q : ℕ := (264 * d ^ 2) / 121
  let s : ℕ := (264 * d ^ 2) % 121
  have hqeq : (264 : ℤ) * (d : ℤ) ^ 2 = 121 * (q : ℤ) + (s : ℤ) := by
    have := Nat.div_add_mod (264 * d ^ 2) 121
    exact_mod_cast this.symm
  have hs_lo : (66 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hmod_lo
  have hs_hi : (s : ℤ) ≤ 110 := by exact_mod_cast hmod_hi
  have hid := id_L4 t
  rw [hd_eq] at hid
  have hL4_le : (d : ℤ) * (p : ℤ) ≤ 11 * (t : ℤ) + 1 := by
    have : d * p = 11 * t + 1 := hL4_eq.symm
    exact_mod_cast this.le
  have h2n : 2 * (121 : ℤ) * (n_poly t : ℤ) =
      2 * (q : ℤ) * 121 * (p : ℤ) ^ 2 + 2 * (s : ℤ) * (p : ℤ) ^ 2 +
      2860 * ((d : ℤ) * (p : ℤ)) - 484 := by
    push_cast at hid
    linear_combination 2 * hid + 2 * (p : ℤ) ^ 2 * hqeq
  have hp_sq : (4096 : ℤ) * (t : ℤ) ≤ (p : ℤ) ^ 2 := by exact_mod_cast hp_big
  have ht_z : (24 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hd_pos : (0 : ℤ) ≤ (d : ℤ) * (p : ℤ) := by positivity
  refine multiplicity_choose_ge_two hp h1 ?_
  refine mod_ge_half_of_int_bounds (a2 := 121) (pow_pos hp.pos 2) (by norm_num) (q := q) ?_ ?_ <;>
    (push_cast; nlinarith)

end Erdos727
