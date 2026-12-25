import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hensel Bijection and Exact Base-`p` Digit Counting

For a quadratic polynomial `A(k) = a0 + M * k + c2 * p * k^2` over `ℕ` (or `ℤ`)
with `p` prime and `¬(p ∣ M)`, the map `k ↦ A(k) % p^m` is a bijection on `Fin (p^m)`
for every `m ≥ 1`.

Consequently, over any complete block `k ∈ [0, p^m)`, the number of `k` whose first `m`
base-`p` digits satisfy `d_1 < (p - 1) / 2` and `d_s < (p + 1) / 2` (`2 ≤ s ≤ m`) is
exactly `((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1)`.
-/

namespace Erdos727

/-- Quadratic valuation polynomial `A(k) = a0 + M * k + c2 * p * k^2` modulo `p^m`. -/
def quadA (a0 M c2 p k : ℕ) : ℕ := a0 + M * k + c2 * p * k ^ 2

/-- Key congruence difference identity in `ℤ`:
    `quadA(k2) - quadA(k1) = (k2 - k1) * (M + c2 * p * (k1 + k2))`. -/
lemma quadA_sub_eq (a0 M c2 p k1 k2 : ℕ) :
    (quadA a0 M c2 p k2 : ℤ) - (quadA a0 M c2 p k1 : ℤ) =
    ((k2 : ℤ) - (k1 : ℤ)) * ((M : ℤ) + (c2 : ℤ) * (p : ℤ) * ((k1 : ℤ) + (k2 : ℤ))) := by
  unfold quadA; push_cast; ring

/-- `k ↦ quadA(k) % p^m` is injective on `Fin (p^m)` whenever `p` is prime and `¬(p ∣ M)`. -/
theorem quadA_mod_injective {p a0 M c2 m : ℕ} (hp : p.Prime) (hM : ¬(p ∣ M)) :
    Function.Injective (fun k : Fin (p ^ m) => (⟨quadA a0 M c2 p k.val % p ^ m,
      Nat.mod_lt _ (pow_pos hp.pos m)⟩ : Fin (p ^ m))) := by
  intro k1 k2 heq
  have hmod : quadA a0 M c2 p k1.val % p ^ m = quadA a0 M c2 p k2.val % p ^ m :=
    congrArg Fin.val heq
  have hdvd : (p : ℤ) ^ m ∣ (quadA a0 M c2 p k2.val : ℤ) - (quadA a0 M c2 p k1.val : ℤ) := by
    have hm : (quadA a0 M c2 p k1.val : ℤ) % (p : ℤ) ^ m =
              (quadA a0 M c2 p k2.val : ℤ) % (p : ℤ) ^ m := by
      exact_mod_cast hmod
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, hm, sub_self, Int.zero_emod]
  rw [quadA_sub_eq] at hdvd
  -- Pass to `ℕ` via `natAbs` to avoid extra `IsCoprime` imports
  set d : ℕ := ((k2.val : ℤ) - (k1.val : ℤ)).natAbs
  set w : ℕ := ((M : ℤ) + (c2 : ℤ) * (p : ℤ) * ((k1.val : ℤ) + (k2.val : ℤ))).natAbs
  have hw_eq : w = M + c2 * p * (k1.val + k2.val) := by
    have hcast : (M : ℤ) + (c2 : ℤ) * (p : ℤ) * ((k1.val : ℤ) + (k2.val : ℤ)) =
        ((M + c2 * p * (k1.val + k2.val) : ℕ) : ℤ) := by push_cast; ring
    change ((M : ℤ) + (c2 : ℤ) * (p : ℤ) * ((k1.val : ℤ) + (k2.val : ℤ))).natAbs = _
    rw [hcast, Int.natAbs_natCast]
  have hnot_dvd_w : ¬(p ∣ w) := by
    rw [hw_eq]
    intro h
    have h2 : p ∣ c2 * p * (k1.val + k2.val) :=
      ⟨c2 * (k1.val + k2.val), by ring⟩
    exact hM ((Nat.dvd_add_left h2).mp h)
  have hdvd_nat : p ^ m ∣ d * w := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    have hp_abs : ((p : ℤ) ^ m).natAbs = p ^ m := by
      rw [← Int.natCast_pow, Int.natAbs_natCast]
    rw [hp_abs, Int.natAbs_mul] at this
    exact this
  have hcop : Nat.Coprime (p ^ m) w := (hp.coprime_iff_not_dvd.mpr hnot_dvd_w).pow_left m
  have hkdvd : p ^ m ∣ d := hcop.dvd_of_dvd_mul_right hdvd_nat
  have hd_lt : d < p ^ m := by
    have h1 := k1.isLt
    have h2 := k2.isLt
    omega
  have hd_zero : d = 0 := by
    by_contra hd0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hkdvd
    omega
  exact Fin.ext (by omega)

/-- Hensel bijection: `k ↦ quadA(k) % p^m` is bijective on `Fin (p^m)` for `p` prime, `¬(p ∣ M)`. -/
theorem quadA_mod_bijective {p a0 M c2 m : ℕ} (hp : p.Prime) (hM : ¬(p ∣ M)) :
    Function.Bijective (fun k : Fin (p ^ m) => (⟨quadA a0 M c2 p k.val % p ^ m,
      Nat.mod_lt _ (pow_pos hp.pos m)⟩ : Fin (p ^ m))) := by
  let f : Fin (p ^ m) → Fin (p ^ m) := fun k =>
    ⟨quadA a0 M c2 p k.val % p ^ m, Nat.mod_lt _ (pow_pos hp.pos m)⟩
  have hinj : Function.Injective f := quadA_mod_injective hp hM
  refine ⟨hinj, fun y => ?_⟩
  have hcard : (Finset.univ.image f).card = Finset.univ.card :=
    Finset.card_image_of_injective Finset.univ hinj
  have heq : Finset.univ.image f = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
  have hy : y ∈ Finset.univ.image f := by rw [heq]; exact Finset.mem_univ y
  rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- Predicate: the first `m` base-`p` digits of `x` satisfy `d_1 < (p - 1) / 2` and
    `d_s < (p + 1) / 2` for `2 ≤ s ≤ m` (1-indexed, so `s = r + 1`). -/
def badDigits (p m x : ℕ) : Prop :=
  (x % p < (p - 1) / 2) ∧ ∀ r ∈ Finset.Ico 1 m, (x / p ^ r) % p < (p + 1) / 2

instance instDecidableBadDigits (p m x : ℕ) : Decidable (badDigits p m x) := by
  unfold badDigits
  infer_instance

/-- `badDigits p m x` depends only on `x % p^m`. -/
lemma badDigits_mod_eq {p m x : ℕ} (_hm : 1 ≤ m) :
    badDigits p m (x % p ^ m) ↔ badDigits p m x := by
  unfold badDigits
  constructor <;> rintro ⟨h0, hs⟩
  · refine ⟨?_, ?_⟩
    · have hdvd : p ∣ p ^ m := dvd_pow_self p (by omega)
      rwa [Nat.mod_mod_of_dvd x hdvd] at h0
    · intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨_, hrm⟩
      have hdiv : ((x % p ^ m) / p ^ r) % p = (x / p ^ r) % p := by
        have hpow : p ^ m = p ^ r * p ^ (m - r) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, Nat.mod_mul_right_div_self]
        have hdvd : p ∣ p ^ (m - r) := dvd_pow_self p (by omega)
        exact Nat.mod_mod_of_dvd _ hdvd
      rw [← hdiv]
      exact hs r hr
  · refine ⟨?_, ?_⟩
    · have hdvd : p ∣ p ^ m := dvd_pow_self p (by omega)
      rwa [Nat.mod_mod_of_dvd x hdvd]
    · intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨_, hrm⟩
      have hdiv : ((x % p ^ m) / p ^ r) % p = (x / p ^ r) % p := by
        have hpow : p ^ m = p ^ r * p ^ (m - r) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, Nat.mod_mul_right_div_self]
        have hdvd : p ∣ p ^ (m - r) := dvd_pow_self p (by omega)
        exact Nat.mod_mod_of_dvd _ hdvd
      rw [hdiv]
      exact hs r hr

/-- Exact count of `x ∈ [0, p^m)` satisfying `badDigits p m x` (for odd `p ≥ 3`, `m ≥ 1`). -/
theorem card_badDigits {p m : ℕ} (hp : 3 ≤ p) (hm : 1 ≤ m) :
    ((Finset.range (p ^ m)).filter (fun x => badDigits p m x)).card =
    ((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, pow_one, Nat.sub_self, pow_zero, mul_one]
      have heq : (Finset.range p).filter (fun x => badDigits p 1 x) = Finset.range ((p - 1) / 2) := by
        ext x
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
        unfold badDigits
        constructor
        · rintro ⟨hx, h0, _⟩; rwa [Nat.mod_eq_of_lt hx] at h0
        · intro hx
          refine ⟨by omega, ?_, ?_⟩
          · rw [Nat.mod_eq_of_lt (by omega)]; exact hx
          · intro r hr
            rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
            exact absurd (lt_of_le_of_lt hr1 hr2) (lt_irrefl 1)
      rw [heq, Finset.card_range]
    | succ k' =>
      let m' := k' + 1
      have hm' : 1 ≤ m' := by omega
      have hrec : ((Finset.range (p ^ (m' + 1))).filter (fun x => badDigits p (m' + 1) x)).card =
          ((Finset.range (p ^ m')).filter (fun x => badDigits p m' x)).card * ((p + 1) / 2) := by
        let S := (Finset.range (p ^ m')).filter (fun y => badDigits p m' y)
        let D := Finset.range ((p + 1) / 2)
        have hbij : ((Finset.range (p ^ (m' + 1))).filter (fun x => badDigits p (m' + 1) x)).card =
            (S ×ˢ D).card := by
          refine Finset.card_bij (fun x _ => (x % p ^ m', x / p ^ m')) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_filter, Finset.mem_range] at hx
            rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
            have hpm : 0 < p ^ m' := pow_pos (by omega) m'
            refine ⟨⟨Nat.mod_lt x hpm, ?_⟩, ?_⟩
            · rw [badDigits_mod_eq hm']
              refine ⟨hx.2.1, fun r hr => ?_⟩
              rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩
              exact hx.2.2 r (Finset.mem_Ico.mpr ⟨hr1, by omega⟩)
            · have hlt : x / p ^ m' < p := by
                rw [Nat.div_lt_iff_lt_mul hpm]
                have hp_eq : p * p ^ m' = p ^ (m' + 1) := by dsimp only [m']; ring
                rw [hp_eq]; exact hx.1
              have htop := hx.2.2 m' (Finset.mem_Ico.mpr ⟨hm', by omega⟩)
              rwa [Nat.mod_eq_of_lt hlt] at htop
          · intro x1 _ x2 _ heq
            simp only [Prod.mk.injEq] at heq
            have h1 := Nat.div_add_mod x1 (p ^ m')
            have h2 := Nat.div_add_mod x2 (p ^ m')
            rw [← h1, ← h2, heq.1, heq.2]
          · intro ⟨y, d⟩ hyd
            rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hyd
            refine ⟨y + p ^ m' * d, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_range]
              have hpm : 0 < p ^ m' := pow_pos (by omega) m'
              have hd_lt_p : d < p := by omega
              refine ⟨?_, ?_, ?_⟩
              · calc y + p ^ m' * d < p ^ m' + p ^ m' * d := by omega
                  _ = p ^ m' * (d + 1) := by ring
                  _ ≤ p ^ m' * p := Nat.mul_le_mul_left _ (by omega)
                  _ = p ^ (m' + 1) := by dsimp only [m']; ring
              · have hdvd : p ∣ p ^ m' := dvd_pow_self p (by omega)
                have : (y + p ^ m' * d) % p = y % p := by
                  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
                rw [this]; exact hyd.1.2.1
              · intro r hr
                rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩
                by_cases hlt_r : r < m'
                · have hpow : p ^ m' = p ^ r * p ^ (m' - r) := by rw [← pow_add]; congr 1; omega
                  have hdiv : (y + p ^ m' * d) / p ^ r = y / p ^ r + p ^ (m' - r) * d := by
                    rw [hpow, show p ^ r * p ^ (m' - r) * d = p ^ r * (p ^ (m' - r) * d) by ring]
                    exact Nat.add_mul_div_left y _ (pow_pos (by omega) r)
                  rw [hdiv]
                  have hdvd : p ∣ p ^ (m' - r) := dvd_pow_self p (by omega)
                  have hm_eq : (y / p ^ r + p ^ (m' - r) * d) % p = (y / p ^ r) % p := by
                    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
                  rw [hm_eq]; exact hyd.1.2.2 r (Finset.mem_Ico.mpr ⟨hr1, hlt_r⟩)
                · have hr_eq : r = m' := by omega
                  subst hr_eq
                  rw [Nat.add_mul_div_left y d hpm, Nat.div_eq_of_lt hyd.1.1, zero_add,
                      Nat.mod_eq_of_lt hd_lt_p]
                  exact hyd.2
            · have hpm : 0 < p ^ m' := pow_pos (by omega) m'
              ext
              · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyd.1.1]
              · rw [Nat.add_mul_div_left y d hpm, Nat.div_eq_of_lt hyd.1.1, zero_add]
        rw [hbij, Finset.card_product, Finset.card_range]
      rw [hrec, ih hm']
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      ring

/-- Exact Hensel digit count on a full block `k ∈ [0, p^m)` for `quadA`. -/
theorem card_badDigits_quadA {p a0 M c2 m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hM : ¬(p ∣ M)) (hm : 1 ≤ m) :
    ((Finset.range (p ^ m)).filter (fun k => badDigits p m (quadA a0 M c2 p k))).card =
    ((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1) := by
  let f : Fin (p ^ m) → Fin (p ^ m) :=
    fun k => ⟨quadA a0 M c2 p k.val % p ^ m, Nat.mod_lt _ (pow_pos hp.pos m)⟩
  have hbij : Function.Bijective f := quadA_mod_bijective hp hM
  have hcard_eq :
      ((Finset.range (p ^ m)).filter (fun k => badDigits p m (quadA a0 M c2 p k))).card =
      ((Finset.range (p ^ m)).filter (fun x => badDigits p m x)).card := by
    refine Finset.card_bij (fun k _ => quadA a0 M c2 p k % p ^ m) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨Nat.mod_lt _ (pow_pos hp.pos m), (badDigits_mod_eq hm).mpr hk.2⟩
    · intro k1 hk1 k2 hk2 heq
      rw [Finset.mem_filter, Finset.mem_range] at hk1 hk2
      have hfin : f ⟨k1, hk1.1⟩ = f ⟨k2, hk2.1⟩ := Fin.ext heq
      exact congrArg Fin.val (hbij.1 hfin)
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨k, hk⟩ := hbij.2 ⟨x, hx.1⟩
      have hval : quadA a0 M c2 p k.val % p ^ m = x := congrArg Fin.val hk
      refine ⟨k.val, ?_, hval⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨k.isLt, ?_⟩
      rw [← badDigits_mod_eq hm, hval]
      exact hx.2
  rw [hcard_eq, card_badDigits hp3 hm]

end Erdos727
