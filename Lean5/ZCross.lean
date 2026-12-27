import ZBlock
import ZRelabel
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Opposite corners and short supports

Two endpoint charges control the number of pairs for which at least one
opposite corner is occupied. This count includes degenerate rectangles.
-/

namespace WidthFive
open Finset

set_option maxHeartbeats 4300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 500

variable {m q : ℕ}

def Corner (T : Sub) (i : Col) (U : Sub) (j : Col) : Prop :=
  j ∈ T ∨ i ∈ U

instance (T : Sub) (i : Col) (U : Sub) (j : Col) : Decidable (Corner T i U j) := by
  unfold Corner
  infer_instance

def badPairs (S : Rows m) (E : Ends m q) : ℕ :=
  (univ.filter fun a => Corner (S (E (a,false)).1) (E (a,false)).2
                              (S (E (a,true)).1) (E (a,true)).2).card

@[simp] theorem perm_badPairs (S : Rows m) (E : Ends m q) (π : Perm) :
    badPairs (permRows π S) (permEnds π E) = badPairs S E := by
  simp only [badPairs,permRows,permEnds,permCell,Corner,perm_mem]

namespace Block

variable {k : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}

def plus (T : Sub) (i : Col) := 2*w8 T i + (if ¬Whole T then 1 else 0)

def minus (T : Sub) (i : Col) :=
  2*w8 T i - (if ¬Whole T ∧ T.card = 3 then 1 else 0)

theorem cross_rows : ∀ T ∈ allSets, Admitted special T →
    ∀ b ∈ T.powerset, b.card = 1 ∨ b.card = 2 →
      (∑ i ∈ T \ b, plus T i) ≤ 2 * (if b.card = 1 then 9 else fee8 b) ∧
      (∑ i ∈ T \ b, minus T i) + (if ¬Whole T then 4 else 0) ≤
        2 * (if b.card = 1 then 9 else fee8 b) := by decide +kernel

theorem cross_edges : ∀ T ∈ allSets, 2 ≤ T.card → Admitted special T → ∀ i ∈ T,
    ∀ U ∈ allSets, 2 ≤ U.card → Admitted special U → ∀ j ∈ U,
      (16 + (if Corner T i U j then 1 else 0) ≤ plus T i + plus U j ∧
       16 ≤ minus T i + minus U j + (if Corner T i U j then 1 else 0)) ∨
       ¬Allowed special T i U j := by decide +kernel

theorem cross_bounds (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    16*q + badPairs S E ≤ 2*(52+9*k) ∧
    16*q + 4*badCount S ≤ 2*(52+9*k) + badPairs S E := by
  have rows (r : Fin (k+10)) :=
    cross_rows _ (mem_allSets _) (hp.admitted r) (B r) (mem_powerset.mpr (h.sub r)) (hb.shape r)
  have edges (a : Fin q) :=
    (cross_edges _ (mem_allSets _) (h.support_large hb (a,false)) (hp.admitted _)
            _ (h.endpoint (a,false))
            _ (mem_allSets _) (h.support_large hb (a,true)) (hp.admitted _)
            _ (h.endpoint (a,true))).resolve_right (not_not.mpr (hp.allowed h hb a))
  have hp₁ := sum_le_sum (s := univ) (fun r _ => (rows r).1)
  have hp₂ := sum_le_sum (s := univ) (fun r _ => (rows r).2)
  have he₁ := sum_le_sum (s := univ) (fun a _ => (edges a).1)
  have he₂ := sum_le_sum (s := univ) (fun a _ => (edges a).2)
  have h₁ := h.sum_edges (fun u => plus (S u.1) u.2)
  have h₂ := h.sum_edges (fun u => minus (S u.1) u.2)
  simp only at h₁ h₂
  have hf := hb.prices fee8 9
  rw [fee8_total] at hf
  rw [h₁, ← mul_sum] at hp₁
  rw [sum_add_distrib, h₂, ← sum_filter, ← mul_sum] at hp₂
  rw [sum_add_distrib, ← sum_filter] at he₁ he₂
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,Fintype.card_fin] at hp₂ he₁ he₂
  unfold badPairs badCount
  omega

end Block
end WidthFive
