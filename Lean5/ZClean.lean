import ZSharpBase

/-!
# Pairs outside the three full-support channels

The bound counts each pair once. Good pairs have two whole supports
and lie in one of the three indicated pairs of disjoint endpoint groups.
-/

namespace WidthFive
open Finset

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 850

variable {m q : ℕ}

def DirectedChannel (T : Sub) (i : Col) (U : Sub) (j : Col) : Prop :=
  (T = {0,1,2,3} ∧ i ∈ A ∧ U = {2,3,4} ∧ j = center) ∨
  (T = {0,1,2,3} ∧ i ∈ Bside ∧ U = {0,1,4} ∧ j = center) ∨
  (T = {0,1,4} ∧ i ∈ A ∧ U = {2,3,4} ∧ j ∈ Bside)

def Channel (T : Sub) (i : Col) (U : Sub) (j : Col) : Prop :=
  DirectedChannel T i U j ∨ DirectedChannel U j T i

instance (T : Sub) (i : Col) (U : Sub) (j : Col) :
    Decidable (Channel T i U j) := by
  unfold Channel DirectedChannel
  infer_instance

def outside (S : Rows m) (E : Ends m q) : ℕ :=
  (univ.filter fun a => ¬Channel (S (E (a,false)).1) (E (a,false)).2
                                 (S (E (a,true)).1) (E (a,true)).2).card

namespace Block

variable {k : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}

theorem channel_edges : ∀ T ∈ allSets, 2 ≤ T.card → Admitted special T → ∀ i ∈ T,
    ∀ U ∈ allSets, 2 ≤ U.card → Admitted special U → ∀ j ∈ U,
      ((Corner T i U j → ¬Channel T i U j) ∧
       16 + (if ¬Channel T i U j then 1 else 0) ≤ plus T i + plus U j) ∨
       ¬Allowed special T i U j := by decide +kernel

theorem channel_bounds (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    badPairs S E ≤ outside S E ∧ 16*q + outside S E ≤ 2*(52+9*k) := by
  have edges (a : Fin q) :=
    (channel_edges _ (mem_allSets _) (h.support_large hb (a,false)) (hp.admitted _)
            _ (h.endpoint (a,false))
            _ (mem_allSets _) (h.support_large hb (a,true)) (hp.admitted _)
            _ (h.endpoint (a,true))).resolve_right (not_not.mpr (hp.allowed h hb a))
  constructor
  · apply card_le_card
    intro a ha
    obtain ⟨h₀,h₁⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h₀,(edges a).1 h₁⟩
  have rows (r : Fin (k+10)) :=
    cross_rows _ (mem_allSets _) (hp.admitted r) (B r) (mem_powerset.mpr (h.sub r)) (hb.shape r)
  have hr := sum_le_sum (s := univ) (fun r _ => (rows r).1)
  have he := sum_le_sum (s := univ) (fun a _ => (edges a).2)
  have h₁ := h.sum_edges (fun u => plus (S u.1) u.2)
  simp only at h₁
  have hf := hb.prices fee8 9
  rw [fee8_total] at hf
  rw [h₁, ← mul_sum] at hr
  rw [sum_add_distrib, ← sum_filter] at he
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,Fintype.card_fin] at he
  unfold outside
  omega

end Block

theorem full_channels {B S : Rows m} {E : Ends m q}
    (hm : 10 ≤ m) (hb : MaximumBase B) (h : Valid B S E) (hq : m < q+4) :
    ∃ π : Perm, Matches (permRows π S) special ∧ Build.covered (permRows π S) ∧
      8*q + badCount (permRows π S) + 38 ≤ 9*m ∧
      16*q + 4*badCount (permRows π S) + 76 ≤ 18*m + badPairs S E ∧
      badPairs S E ≤ outside (permRows π S) (permEnds π E) ∧
      16*q + outside (permRows π S) (permEnds π E) + 76 ≤ 18*m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hk
  subst m
  obtain ⟨π,hp,hc,h₁,_,h₂⟩ := joint_stability hm hb h hq
  obtain ⟨h₃,h₄⟩ := Block.channel_bounds (h.permute π) (h.permutedFrame hb.size_eq π) hp
  rw [perm_badPairs] at h₃
  exact ⟨π,hp,hc,h₁,h₂,h₃,by omega⟩

theorem fixed_deficit_channels {t : ℕ} (hm : start t ≤ m) :
    ∃ (B S : Rows m) (E : Ends m (F m - t)), MaximumBase B ∧ Valid B S E ∧
      Matches S special ∧ badCount S = rowLimit m t ∧
      badPairs S E = 2*rowLimit m t ∧ outside S E = 2*rowLimit m t := by
  have ⟨hl,_⟩ := forced_at (m := m) (t := t) (by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 10 ≤ m by omega)
  rw [Nat.add_comm] at hk
  subst m
  obtain ⟨B,S,E,hb,h,hp,hr,hj⟩ := fixed_deficit_attainment hm
  have hf := (base_bound h.free).2 hb.size_eq
  obtain ⟨h₁,h₂⟩ := Block.channel_bounds h hf hp
  obtain ⟨_,_,_,_,_,_,_,he⟩ := saturated_from hm
  exact ⟨B,S,E,hb,h,hp,hr,hj,by omega⟩

end WidthFive
