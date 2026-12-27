import ZRelabel
import ZBlock

namespace WidthFive
open Finset

variable {m : ℕ} {S : Rows m}

def CenterOf (S : Rows m) (v : Col) : Prop :=
  ∀ U ∈ subsets 3, profile S U = 0 → v ∈ U

def SideOf (S : Rows m) (v : Col) (T : Sub) : Prop :=
  T.card = 2 ∧ v ∉ T ∧ profile S (insert v T) = 2

theorem center_table : ∀ v : Col,
    (∀ U ∈ subsets 3, special U = 0 → v ∈ U) ↔ v = center := by
  decide +kernel

theorem side_table : ∀ T ∈ allSets,
    (T.card = 2 ∧ center ∉ T ∧ special (insert center T) = 2) ↔ T = A ∨ T = Bside := by
  decide +kernel

theorem Matches.center_special (hp : Matches S special) (v : Col) :
    CenterOf S v ↔ v = center := by
  rw [← center_table]
  constructor
  · intro h U hu h0
    exact h U hu ((hp U (mem_subsets.mp hu)).trans h0)
  · intro h U hu h0
    exact h U hu ((hp U (mem_subsets.mp hu)).symm.trans h0)

theorem Matches.side_special (hp : Matches S special) (T : Sub) :
    SideOf S center T ↔ T = A ∨ T = Bside := by
  rw [← side_table T (mem_allSets T)]
  constructor
  · rintro ⟨hc,hn,he⟩
    refine ⟨hc,hn,?_⟩
    rw [← hp _ (by simp [card_insert_of_notMem hn,hc])]
    exact he
  · rintro ⟨hc,hn,he⟩
    refine ⟨hc,hn,?_⟩
    rw [hp _ (by simp [card_insert_of_notMem hn,hc])]
    exact he

@[simp] theorem perm_insert (π : Perm) (v : Col) (T : Sub) :
    permSet π (insert v T) = insert (π v) (permSet π T) := by
  ext i
  obtain ⟨x,rfl⟩ := π.surjective i
  simp

theorem center_unscale (π : Perm) (v : Col) :
    CenterOf S v ↔ CenterOf (permRows π S) (π v) := by
  constructor
  · intro h U hu hz
    have he := h (permSet π.symm U) (by simpa only [mem_subsets,perm_card] using hu)
      (by rw [← perm_profile π S,perm_inverse];exact hz)
    rw [← perm_inverse π U,perm_mem]
    exact he
  · intro h U hu hz
    exact perm_mem.mp (h (permSet π U) (by simpa only [mem_subsets,perm_card] using hu)
      (by rw [perm_profile]; exact hz))

theorem side_unscale (π : Perm) (v : Col) (U : Sub) :
    SideOf S v U ↔ SideOf (permRows π S) (π v) (permSet π U) := by
  simp only [SideOf, perm_card, perm_mem, ← perm_insert, perm_profile]

theorem unique_partition {π σ : Perm}
    (hπ : Matches (permRows π S) special) (hσ : Matches (permRows σ S) special) :
    π.symm center = σ.symm center ∧
    ({permSet π.symm A, permSet π.symm Bside} : Finset Sub) =
      {permSet σ.symm A, permSet σ.symm Bside} := by
  have hc : CenterOf S (π.symm center) := by
    rw [center_unscale π, hπ.center_special, Equiv.apply_symm_apply]
  have ce : π.symm center = σ.symm center := by
    rw [center_unscale σ,hσ.center_special] at hc
    exact σ.injective (hc.trans (σ.apply_symm_apply center).symm)
  refine ⟨ce,?_⟩
  have sideSets (ρ : Perm) (hρ : Matches (permRows ρ S) special) (T : Sub) :
      T ∈ ({permSet ρ.symm A, permSet ρ.symm Bside} : Finset Sub) ↔
      SideOf S (ρ.symm center) T := by
    have he (U : Sub) : T = permSet ρ.symm U ↔ permSet ρ T = U := by
      constructor
      · rintro rfl
        exact perm_inverse ρ U
      · rintro rfl
        exact (perm_inverse ρ.symm T).symm
    rw [side_unscale ρ, Equiv.apply_symm_apply, hρ.side_special]
    simp only [mem_insert, mem_singleton, he]
  ext T
  rw [sideSets π hπ, sideSets σ hσ, ce]

end WidthFive
