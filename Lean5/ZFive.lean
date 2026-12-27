import ZUpper
import ZLower
import ZUnique

/-!
# Exact formula, threshold and period in five columns

All statements here concern actual grids with disjoint pairs of cells. No
realizability assumption on a linear or integer program is required.
-/

namespace WidthFive

theorem MaximumBase.size_eq {k : ℕ} {B : Rows (k+10)} (hb : MaximumBase B) :
    size B = k+20 := by
  obtain ⟨D,T,F,h,hD⟩ := lower k
  have ht := hb.2 D h.free
  have hf := (base_bound hb.1).1
  omega

theorem attainable_le {k n : ℕ} (h : attainable (k+10) n) :
    n ≤ k+20+extra k := by
  obtain ⟨q,B,S,E,hb,hv,rfl⟩ := h
  have ht := hb.size_eq
  exact Nat.add_le_add (le_of_eq ht) (upper hv ht)

theorem isGreatest (k : ℕ) :
    IsGreatest {n : ℕ | attainable (k+10) n} (k+20+extra k) := by
  constructor
  · obtain ⟨B,S,E,h,hsize⟩ := lower k
    have hb : MaximumBase B := by
      refine ⟨h.free, fun D hD => ?_⟩
      have := (base_bound hD).1
      omega
    exact ⟨extra k,B,S,E,hb,h,by rw [hsize]⟩
  · exact fun _ hn => attainable_le hn

theorem zL_shift (k : ℕ) : zL (k+10) = k+20+extra k :=
  (isGreatest k).csSup_eq

theorem formula (m : ℕ) (hm : 10 ≤ m) :
    zL m = m+10 + ((9*m-38)/8 -
      (if m = 14 ∨ m = 15 ∨ m = 17 ∨ m = 23 then 1 else 0)) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hk
  subst m
  rw [zL_shift, extra]
  split_ifs <;> omega

theorem twelve_by_five : zL 12 = 30 := by
  rw [formula 12 (by decide)]
  decide

theorem one_third {m q : ℕ} {B S : Rows m} {E : Ends m q}
    (hm : 10 ≤ m) (hb : MaximumBase B) (h : Valid B S E) :
    3*q + size B ≤ 5*m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hk
  subst m
  have hB := hb.size_eq
  have hq := upper h hB
  unfold extra at hq
  omega

/-- The surplus over the maximum rectangle-free base for m ≥ 10. -/
noncomputable def F (m : ℕ) := zL m - (m+10)

/-- The difference F(m) - 9m/8 repeats, written without fractions. -/
def PeriodicFrom (t p : ℕ) : Prop :=
  ∀ m : ℕ, t ≤ m → 8*F (m+p) = 8*F m + 9*p

theorem F_formula (m : ℕ) (hm : 10 ≤ m) :
    F m = (9*m-38)/8 - (if m=14 ∨ m=15 ∨ m=17 ∨ m=23 then 1 else 0) := by
  rw [F, formula m hm, Nat.add_sub_cancel_left]

theorem period_eight : PeriodicFrom 24 8 := by
  intro m hm
  rw [F_formula _ (by omega), F_formula _ (by omega)]
  split_ifs <;> omega

theorem minimal {t p : ℕ} (hp : 0 < p) (h : PeriodicFrom t p) :
    24 ≤ t ∧ 8 ∣ p := by
  have ht := h t le_rfl
  have hd : 8 ∣ p := by omega
  refine ⟨?_,hd⟩
  by_contra! hl
  have hs := h 23 (by omega)
  rw [F_formula _ (by omega), F_formula _ (by omega)] at hs
  split_ifs at hs <;> omega

end WidthFive

#print axioms WidthFive.isGreatest
#print axioms WidthFive.formula
#print axioms WidthFive.twelve_by_five
#print axioms WidthFive.one_third
#print axioms WidthFive.period_eight
#print axioms WidthFive.minimal
#print axioms WidthFive.structural
#print axioms WidthFive.optimal_structure
#print axioms WidthFive.unique_partition
