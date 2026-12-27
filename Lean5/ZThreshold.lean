import ZShadow
import ZLowerTables

/-!
# Sharpness of the support threshold

The two initial arrays and the two-row extension are explicit cell grids.
The extension cannot witness a (C3) violation in an existing edge.
-/

namespace WidthFive
open Finset Build

namespace Threshold

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 500

variable {m q : ℕ} {B S : Rows m} {E : Ends m q}

def base : Rows 2 := fun i => if i = 0 then {1} else {0}
def rows : Rows 2 := fun i => if i = 0 then {1,2,3} else {0,2,4}
def ends : Ends 2 2 := fun a =>
  if a.1 = 0 then (if a.2 then (1,4) else (0,2))
  else (if a.2 then (1,2) else (0,3))

theorem base_size : size base = 2 := by decide +kernel

theorem sparse_base : sparse base := by unfold sparse; decide +kernel

theorem template : Valid base rows ends := by
  constructor
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel

/-- New rows cannot violate C3 for the given pair. -/
def safePair (S : Rows m) (p q : Cell m) : Prop :=
  ∀ t : Fin 2, ∀ u : Col, u ≠ p.2 → u ≠ q.2 →
    u ∈ rows t → p.2 ∈ rows t → q.2 ∈ rows t → u ∈ S p.1 → u ∈ S q.1 → False

def safeAll (S : Rows m) (E : Ends m q) : Prop :=
  ∀ a, safePair S (E (a,false)) (E (a,true))

theorem new_clean : ∀ a : Fin 2, ∀ u : Col, u ≠ (ends (a,false)).2 →
    u ≠ (ends (a,true)).2 → u ∈ rows (ends (a,false)).1 →
    u ∈ rows (ends (a,true)).1 → False := by decide +kernel

theorem new_safe : safeAll rows ends := by
  unfold safeAll safePair
  decide +kernel

theorem keep_safe (he : safeAll S E) :
    safeAll (Fin.append S rows) (joinEnds E ends) := by
  intro a
  induction a using Fin.addCases with
  | left i => simpa only [joinL,liftL,safePair,Fin.append_left] using he i
  | right i => simpa only [joinR,liftR,safePair,Fin.append_right] using new_safe i

theorem keep_good (h : Valid B S E) (he : safeAll S E) :
    Valid (Fin.append B base) (Fin.append S rows) (joinEnds E ends) := by
  refine ⟨append_free h.free sparse_base,join_inj h.inj template.inj,?_,?_,?_,?_⟩
  · rintro ⟨i,x⟩
    induction i using Fin.addCases with
    | left j => simpa only [joinL,liftL,Fin.append_left] using h.fresh (j,x)
    | right j => simpa only [joinR,liftR,Fin.append_right] using template.fresh (j,x)
  · intro i x
    induction i using Fin.addCases with
    | left j => simpa only [Fin.append_left,append_occ] using h.occ j x
    | right j => simpa only [Fin.append_right,append_occ'] using template.occ j x
  · intro i
    induction i using Fin.addCases with
    | left j =>
      simp only [joinL,liftL,C2,Fin.append_left]
      intro ne
      exact h.c2 j (fun hh => ne (congrArg (Fin.castAdd 2) hh))
    | right j =>
      simp only [joinR,liftR,C2,Fin.append_right]
      intro ne
      exact template.c2 j (fun hh => ne (congrArg (Fin.natAdd m) hh))
  · intro a
    induction a using Fin.addCases with
    | left i =>
      simp only [joinL,liftL,C3,Fin.append_left]
      intro t
      induction t using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        intro h₁ h₂
        exact h.c3 i j (fun hh => h₁ (congrArg (Fin.castAdd 2) hh))
          (fun hh => h₂ (congrArg (Fin.castAdd 2) hh))
      | right j =>
        simp only [Fin.append_right]
        intro _ _
        exact he i j
    | right i =>
      simp only [joinR,liftR,C3,Fin.append_right]
      intro t _ _ u hx hy _ _ _ hx' hy'
      exact new_clean i u hx hy hx' hy'

theorem keep_rich (hs : 7 ≤ (shadow S 1).card) :
    7 ≤ (shadow (Fin.append S rows) 1).card := by
  apply hs.trans
  apply card_le_card
  intro T hT
  obtain ⟨ht,hf⟩ := mem_shadow.mp hT
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (covers S T).card from hf)
  refine mem_shadow.mpr ⟨ht,freq_pos (r := Fin.castAdd 2 r) ?_⟩
  rw [Fin.append_left]
  exact mem_covers.mp hr

def Family (k : ℕ) : Prop :=
  ∃ (B S : Rows (k+10)) (E : Ends (k+10) (k+6)),
    Valid B S E ∧ size B = k+20 ∧ safeAll S E ∧ 7 ≤ (shadow S 1).card

theorem step {k : ℕ} (hf : Family k) : Family (k+2) := by
  obtain ⟨B,S,E,h,hz,hs,hr⟩ := hf
  unfold Family
  rw [show k+2+10 = k+10+2 by omega,show k+2+6 = k+6+2 by omega,
      show k+2+20 = k+20+2 by omega]
  exact ⟨Fin.append B base, Fin.append S rows, joinEnds E ends,
    keep_good h hs,by rw [append_size,hz,base_size],keep_safe hs,keep_rich hr⟩

theorem first0 : Family 0 := by
  refine ⟨k0.B,k0.S,k0.E,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel
  · unfold safeAll safePair
    decide +kernel
  · decide +kernel

theorem first1 : Family 1 := by
  refine ⟨k1.B,k1.S,k1.E,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel
  · unfold safeAll safePair
    decide +kernel
  · decide +kernel

theorem all (k : ℕ) : Family k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact first0
    | 1 => exact first1
    | n+2 => exact step (ih n (by omega))

end Threshold

theorem thresholdSharp (k : ℕ) :
    ∃ (B S : Rows (k+10)) (E : Ends (k+10) (k+6)),
      MaximumBase B ∧ Valid B S E ∧ ∀ π : Perm, ¬ Matches (permRows π S) special := by
  obtain ⟨B,S,E,h,hz,_,hr⟩ := Threshold.all k
  have hb : MaximumBase B := ⟨h.free,fun D hD => by have := (base_bound hD).1; omega⟩
  exact ⟨B,S,E,hb,h,rich_obstruction hr⟩

end WidthFive
