import ZFive
import ZCross
import ZThreshold
import ZSatBuild

/-!
# Joint stability in width five

The row deficit and the number of pairs with occupied opposite corners have
simultaneously sharp bounds. The configurations here are genuine cell grids.
-/

namespace WidthFive
open Finset

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

theorem allowed_cover : ∀ U ∈ allSets, Admitted special U →
    ∃ j : Fin 3, ∀ x : Col, x ∈ U → x ∈ Build.pattern j := by
  decide +kernel

theorem Matches.covered {m : ℕ} {S : Rows m} (hp : Matches S special) :
    Build.covered S :=
  fun r => allowed_cover _ (mem_allSets _) (hp.admitted r)

theorem pattern_good : ∀ j : Fin 3, ∀ T ∈ (Build.pattern j).powersetCard 3,
    special T = 2 := by decide +kernel

theorem Build.covered.triples {m : ℕ} {S : Rows m} (hc : Build.covered S) :
    ∀ r, ∀ T ∈ (S r).powersetCard 3, special T = 2 := by
  intro r T ht
  obtain ⟨j,hj⟩ := hc r
  obtain ⟨hsub,h3⟩ := mem_powersetCard.mp ht
  exact pattern_good j T (mem_powersetCard.mpr ⟨fun x hx => hj x (hsub hx),h3⟩)

/-- Bounds in terms of the actual number of rows. The threshold is m-4. -/
theorem joint_stability {m q : ℕ} {B S : Rows m} {E : Ends m q}
    (hm : 10 ≤ m) (hb : MaximumBase B) (h : Valid B S E) (hq : m < q+4) :
    ∃ π : Perm, Matches (permRows π S) special ∧ Build.covered (permRows π S) ∧
      8*q + badCount (permRows π S) + 38 ≤ 9*m ∧
      16*q + badPairs S E + 76 ≤ 18*m ∧
      16*q + 4*badCount (permRows π S) + 76 ≤ 18*m + badPairs S E := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hk
  subst m
  obtain ⟨π,hp⟩ := forced h hb.size_eq (by omega)
  obtain ⟨h₁,h₂⟩ := Block.cross_bounds (h.permute π) (h.permutedFrame hb.size_eq π) hp
  rw [perm_badPairs] at h₁ h₂
  exact ⟨π,hp,hp.covered,by omega,by omega,by omega⟩

/-- After relabeling the columns, the row bound is an equality. -/
def Saturated (m q r : ℕ) : Prop :=
  ∃ (B S : Rows m) (E : Ends m q), MaximumBase B ∧ Valid B S E ∧
    Matches S special ∧ badCount S = r ∧ 8*q + r + 38 = 9*m

/-- The same grids attain both upper bounds. -/
theorem Saturated.joint {m q r : ℕ} (hm : 10 ≤ m) (hs : Saturated m q r) :
    ∃ (B S : Rows m) (E : Ends m q), MaximumBase B ∧ Valid B S E ∧
      Matches S special ∧ badCount S = r ∧ badPairs S E = 2*r := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hk
  subst m
  obtain ⟨B,S,E,hb,h,hp,hr,he⟩ := hs
  have hf := (base_bound h.free).2 hb.size_eq
  obtain ⟨h₁,h₂⟩ := Block.cross_bounds h hf hp
  exact ⟨B,S,E,hb,h,hp,hr,by omega⟩

def Feasible (k q r : ℕ) : Prop :=
  ∃ s : ℕ, k = 12+8*s+r ∧ q = 20+9*s+r ∧ r ≤ 8+3*s ∧ (s = 0 → 2 ∣ r)

theorem Feasible.saturated {k q r : ℕ} (hc : Feasible k q r) :
    Saturated (k+10) q r := by
  obtain ⟨s,hk,hq,hr,he⟩ := hc
  obtain ⟨B,S,E,h,hb,ht,hd⟩ := saturationWitness s hk hq hr he
  obtain ⟨π,hp⟩ := forced h hb (by omega)
  have hmax : MaximumBase B :=
    ⟨h.free, fun D hD => by have := (base_bound hD).1; omega⟩
  exact ⟨B,S,E,hmax,h,cover_special ht.triples hp,hd,by omega⟩

/-- Least eventual starting point for simultaneous attainment at deficit t. -/
def start (t : ℕ) : ℕ := 22 + 8 * max (t+1) ((11*t+1)/3)

/-- Sharp upper bound on the number of irregular rows at deficit t on the tail. -/
def rowLimit (m t : ℕ) : ℕ := (9*m-38)%8 + 8*t

theorem forced_at {m t : ℕ} (hm : start t ≤ m+1) :
    24 ≤ m ∧ m < F m - t + 4 := by
  unfold start at hm
  have hl : 24 ≤ m := by omega
  rw [F_formula _ (by omega), if_neg (by omega)]
  omega

theorem saturated_from {m t : ℕ} (hm : start t ≤ m) :
    Saturated m (F m - t) (rowLimit m t) := by
  have ⟨hl,_⟩ := forced_at (m := m) (t := t) (by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 10 ≤ m by omega)
  rw [Nat.add_comm] at hk
  subst m
  apply Feasible.saturated
  unfold start at hm
  unfold rowLimit
  rw [F_formula _ (by omega), if_neg (by omega)]
  refine ⟨(k-12)/8-t,by omega,by omega,by omega,?_⟩
  omega

theorem fixed_deficit_upper {m q t : ℕ} {B S : Rows m} {E : Ends m q}
    (hm : start t ≤ m) (hb : MaximumBase B) (h : Valid B S E) (hq : q = F m - t) :
    ∃ π : Perm, Matches (permRows π S) special ∧
      badCount (permRows π S) ≤ rowLimit m t ∧
      badPairs S E ≤ 2*rowLimit m t := by
  have ⟨hl,hh⟩ := forced_at (m := m) (t := t) (by omega)
  obtain ⟨π,hp,_,h₁,h₂,_⟩ := joint_stability (by omega) hb h (by omega)
  rw [F_formula _ (by omega), if_neg (by omega)] at hq
  unfold start at hm
  unfold rowLimit
  exact ⟨π,hp,by omega,by omega⟩

theorem fixed_deficit_attainment {m t : ℕ} (hm : start t ≤ m) :
    ∃ (B S : Rows m) (E : Ends m (F m - t)), MaximumBase B ∧ Valid B S E ∧
      Matches S special ∧ badCount S = rowLimit m t ∧
      badPairs S E = 2*rowLimit m t := by
  apply (saturated_from hm).joint
  unfold start at hm
  omega

end WidthFive
