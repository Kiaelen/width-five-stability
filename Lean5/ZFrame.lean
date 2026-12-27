import ZDefs
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace WidthFive
open Finset

abbrev Sub := Finset Col

def subsets (d : ℕ) : Finset Sub := (univ : Sub).powersetCard d

@[simp] theorem mem_subsets {s : Sub} {d : ℕ} :
    s ∈ subsets d ↔ s.card = d := by simp [subsets]

theorem card_le_five (s : Sub) : s.card ≤ 5 := by
  simpa [Col] using card_le_univ s

theorem card_subsets (d : ℕ) : (subsets d).card = Nat.choose 5 d := by
  simp [subsets, card_powersetCard, Col]

theorem card_pairs : (subsets 2).card = 10 := by rw [card_subsets]; decide

def covers {m : ℕ} (S : Rows m) (U : Sub) : Finset (Fin m) :=
  univ.filter (fun r => U ⊆ S r)

def freq {m : ℕ} (S : Rows m) (U : Sub) : ℕ := (covers S U).card

@[simp] theorem mem_covers {m : ℕ} {S : Rows m} {U : Sub} {r : Fin m} :
    r ∈ covers S U ↔ U ⊆ S r := by simp [covers]

theorem freq_pos {m : ℕ} {S : Rows m} {U : Sub} {r : Fin m} (h : U ⊆ S r) :
    0 < freq S U := card_pos.mpr ⟨r, mem_covers.mpr h⟩

theorem freq_ge_two {m : ℕ} {S : Rows m} {U : Sub} {r s : Fin m}
    (hrs : r ≠ s) (hr : U ⊆ S r) (hs : U ⊆ S s) : 2 ≤ freq S U := by
  by_contra! h
  have hl : (covers S U).card ≤ 1 := Nat.le_of_lt_succ h
  exact hrs (card_le_one.mp hl r (mem_covers.mpr hr) s (mem_covers.mpr hs))

theorem charge {m : ℕ} (S : Rows m) (d : ℕ) (f : Sub → ℕ) :
    (∑ r, ∑ U ∈ (S r).powersetCard d, f U) =
    ∑ U ∈ subsets d, freq S U * f U := by
  have hs (r : Fin m) : (S r).powersetCard d = (subsets d).filter (· ⊆ S r) := by
    ext U
    simp [and_comm]
  simp_rw [hs, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [← sum_filter, sum_const]
  simp [freq, covers]

theorem size_as_sum {m : ℕ} (B : Rows m) : size B = ∑ r, (B r).card := rfl

theorem weight_rows {m : ℕ} (B : Rows m) (d : ℕ) :
    (∑ r, Nat.choose (B r).card d) = ∑ U ∈ subsets d, freq B U := by
  simpa [card_powersetCard] using charge B d (fun _ => 1)

theorem pair_freq_le_one {m : ℕ} {B : Rows m} (h : Free B) {U : Sub}
    (hU : U.card = 2) : freq B U ≤ 1 := by
  rcases card_eq_two.mp hU with ⟨i,j,hij,rfl⟩
  apply card_le_one.mpr
  intro r hr s hs
  by_contra hrs
  simp only [mem_covers, insert_subset_iff, singleton_subset_iff] at hr hs
  exact h r s hrs i j hij hr.1 hr.2 hs.1 hs.2

theorem row_choose (s : Sub) : s.card ≤ 1 + Nat.choose s.card 2 := by
  have h := card_le_five s
  generalize s.card = n at *
  interval_cases n <;> decide

theorem row_equality (s : Sub) (h : s.card = 1 + Nat.choose s.card 2) :
    s.card = 1 ∨ s.card = 2 := by
  have h5 := card_le_five s
  generalize s.card = n at *
  interval_cases n <;> simp_all [Nat.choose]

structure Frame {m : ℕ} (B : Rows m) : Prop where
  shape : ∀ r, (B r).card = 1 ∨ (B r).card = 2
  unit : ∀ U : Sub, U.card = 2 → freq B U = 1

theorem base_bound {m : ℕ} {B : Rows m} (h : Free B) :
    size B ≤ m + 10 ∧ (size B = m+10 → Frame B) := by
  have hr (r : Fin m) (_ : r ∈ (univ : Finset (Fin m))) := row_choose (B r)
  have hp (U : Sub) (hU : U ∈ subsets 2) := pair_freq_le_one h (mem_subsets.mp hU)
  have H := sum_le_sum hr
  have K := sum_le_sum hp
  rw [sum_add_distrib, weight_rows] at H
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one, card_pairs] at H K
  unfold size
  constructor
  · omega
  intro hsize
  refine ⟨fun r => row_equality _ ?_, fun U hU => ?_⟩
  · apply (sum_eq_sum_iff_of_le hr).mp _ r (mem_univ r)
    rw [sum_add_distrib, weight_rows]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
    omega
  · apply (sum_eq_sum_iff_of_le hp).mp _ U (mem_subsets.mpr hU)
    simp only [sum_const, card_pairs, nsmul_eq_mul, Nat.cast_id, mul_one]
    omega

theorem sum_nat_mul {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) :
    (∑ i ∈ s, f i * d) = (∑ i ∈ s, f i) * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [hx, ih, add_mul]

theorem Frame.prices {m : ℕ} {B : Rows m} (h : Frame B)
    (p : Sub → ℕ) (d : ℕ) :
    (∑ r, (if (B r).card = 1 then d else p (B r))) + 10 * d =
    m*d + ∑ U ∈ subsets 2, p U := by
  have heq (r : Fin m) :
      (if (B r).card = 1 then d else p (B r)) + Nat.choose (B r).card 2 * d =
      d + ∑ U ∈ (B r).powersetCard 2, p U := by
    rcases h.shape r with h1 | h2
    · rw [if_pos h1, h1, powersetCard_eq_empty.mpr (by omega : (B r).card < 2)]
      simp [Nat.choose]
    · have hp : (B r).powersetCard 2 = {B r} := by
        rw [← h2, powersetCard_self]
      rw [if_neg (by omega), h2, hp]
      simp [add_comm]
  have H := sum_congr (rfl : (univ : Finset (Fin m)) = univ) (fun r _ => heq r)
  rw [sum_add_distrib, sum_add_distrib, sum_nat_mul, weight_rows, charge] at H
  have h₁ : (∑ U ∈ subsets 2, freq B U) = 10 := by
    calc
      _ = ∑ _U ∈ subsets 2, 1 := sum_congr rfl fun U hU => h.unit U (mem_subsets.mp hU)
      _ = 10 := by simp [card_pairs]
  have h₂ : (∑ U ∈ subsets 2, freq B U * p U) = ∑ U ∈ subsets 2, p U := by
    refine sum_congr rfl fun U hU => ?_
    rw [h.unit U (mem_subsets.mp hU), one_mul]
  simpa only [h₁, h₂, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using H

end WidthFive
