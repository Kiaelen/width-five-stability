import ZClean
import ZNecessary
import ZSharpTail

/-!
# Exact attainment and the least starting point at every deficit

The definitions in ZDefs quantify directly over cells, row supports,
disjoint added pairs and maximum rectangle-free bases.
-/

namespace WidthFive

theorem saturated_iff {k q r : ℕ} :
    Saturated (k+10) q r ↔ Feasible k q r := by
  refine ⟨?_, Feasible.saturated⟩
  rintro ⟨B,S,E,hb,h,hp,rfl,he⟩
  have ht : 8*q + badCount S = 52 + 9*k := by omega
  have hf := (base_bound h.free).2 hb.size_eq
  obtain ⟨h₁,h₂⟩ := defectNecessary h hf hp ht
  exact criteria ht h₁ h₂ (defectParity h hf hp ht)

/-- Saturation forces more than m-4 added pairs. -/
theorem saturated_forced {m q r : ℕ} (hm : 10 ≤ m) (hs : Saturated m q r) :
    m < q+4 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hk
  subst m
  obtain ⟨s,h₁,h₂,_⟩ := saturated_iff.mp hs
  omega

theorem before_impossible {m t : ℕ} (hm : m+1 = start t) :
    ¬ Saturated m (F m - t) (rowLimit m t) := by
  obtain ⟨hl,hn⟩ := before_start hm
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 10 ≤ m by omega)
  rw [Nat.add_comm] at hk
  subst m
  rw [Nat.add_sub_cancel] at hn
  exact fun hs => hn (saturated_iff.mp hs)

/-- The simultaneous row and pair bounds are attained from exactly this order on. -/
theorem least_start (t : ℕ) :
    IsLeast {b : ℕ | ∀ m ≥ b, Saturated m (F m - t) (rowLimit m t)} (start t) := by
  refine ⟨fun _ hm => saturated_from hm,?_⟩
  intro b hb
  by_contra! hlt
  have hh : start t - 1 + 1 = start t := by omega
  exact before_impossible hh (hb _ (by omega))

end WidthFive

#print axioms WidthFive.thresholdSharp
#print axioms WidthFive.joint_stability
#print axioms WidthFive.full_channels
#print axioms WidthFive.Saturated.joint
#print axioms WidthFive.saturated_iff
#print axioms WidthFive.saturated_forced
#print axioms WidthFive.fixed_deficit_upper
#print axioms WidthFive.fixed_deficit_attainment
#print axioms WidthFive.fixed_deficit_channels
#print axioms WidthFive.at_optimum
#print axioms WidthFive.before_impossible
#print axioms WidthFive.least_start
