import ZNecessaryLocal

namespace WidthFive
open Finset

set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 500
set_option synthInstance.maxHeartbeats 500000

variable {k q : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}

namespace Necessary

theorem total (j : Bool) (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    (∑ r, ∑ i ∈ S r \ B r, price j (S r) i) + badCount S * debit j ≤
      k * singleton j + (if j then 1692 else 1652) := by
  have hr (r : Fin (k+10)) (_ : r ∈ (univ : Finset (Fin (k+10)))) :=
    rows j _ (mem_allSets _) (hp.admitted r) _ (mem_powerset.mpr (h.sub r)) (hb.shape r)
  have ht := sum_le_sum hr
  unfold rowCost budget at ht
  rw [sum_add_distrib, ← sum_filter] at ht
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at ht
  have hf := hb.prices (fee j) (singleton j)
  rw [pair_total, Nat.add_mul] at hf
  unfold badCount
  omega

end Necessary
open Necessary

theorem defectNecessary (h : Valid B S E) (hb : Frame B)
    (hp : Matches S special) (he : 8*q + badCount S = 52+9*k) :
    12+badCount S ≤ k ∧ 11*badCount S ≤ 3*k+28 := by
  have l₀ := hp.edge_charge h hb (edges false)
  have l₁ := hp.edge_charge h hb (edges true)
  have t₀ := total false h hb hp
  have t₁ := total true h hb hp
  simp only [debit, Necessary.singleton, Bool.false_eq_true, ↓reduceIte] at t₀ t₁
  omega

namespace Necessary

theorem mod_sum {α : Type*} [DecidableEq α] {F : Finset α} {f g : α → ℕ}
    (h : ∀ i ∈ F, f i % 4 = g i % 4) :
    (∑ i ∈ F, f i) % 4 = (∑ i ∈ F, g i) % 4 := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Nat.add_mod, h a (mem_insert_self a s),
        ih (fun i hi => h i (mem_insert_of_mem hi)), ← Nat.add_mod]

theorem tight_pair (h : Valid B S E) (hb : Frame B) (hp : Matches S special)
    (he : 8*q + badCount S = 52+9*k) (hk : 12+badCount S = k) :
    (∑ r, ∑ i ∈ S r \ B r, label (S r) i) = q * 4 := by
  let W (a : Fin q) :=
    price false (S (E (a,false)).1) (E (a,false)).2 +
    price false (S (E (a,true)).1) (E (a,true)).2
  have hlo (a : Fin q) (_ : a ∈ (univ : Finset (Fin q))) : 256 ≤ W a :=
    (edges false _ (mem_allSets _) (h.support_large hb (a,false)) (hp.admitted _)
      _ (h.endpoint (a,false))
      _ (mem_allSets _) (h.support_large hb (a,true)) (hp.admitted _)
      _ (h.endpoint (a,true))).resolve_right (not_not.mpr (hp.allowed h hb a))
  have hsum : (∑ _a : Fin q, 256) = ∑ a, W a := by
    apply Nat.le_antisymm (sum_le_sum hlo)
    have ht := total false h hb hp
    have hg := h.sum_edges (fun u => price false (S u.1) u.2)
    simp only at hg
    rw [hg] at ht
    change (∑ a, W a) + badCount S*33 ≤ k*289 + 1652 at ht
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    omega
  have hg := h.sum_edges (fun u => label (S u.1) u.2)
  simp only at hg
  rw [hg]
  calc
    _ = ∑ _a : Fin q, 4 := by
      refine sum_congr rfl fun a ha => ?_
      have hW := (sum_eq_sum_iff_of_le hlo).mp hsum a ha
      exact label_edges _ (mem_allSets _) (h.support_large hb (a,false)) (hp.admitted _)
        _ (h.endpoint (a,false))
        _ (mem_allSets _) (h.support_large hb (a,true)) (hp.admitted _)
        _ (h.endpoint (a,true)) hW.symm (hp.allowed h hb a)
    _ = _ := by simp

theorem tight_row (h : Valid B S E) (hb : Frame B) (hp : Matches S special)
    (he : 8*q + badCount S = 52+9*k) (hk : 12+badCount S = k) :
    (∑ r, ∑ i ∈ S r \ B r, label (S r) i) % 4 = (2*badCount S) % 4 := by
  have hr (r : Fin (k+10)) (_ : r ∈ (univ : Finset (Fin (k+10)))) :=
    rows false _ (mem_allSets _) (hp.admitted r) _ (mem_powerset.mpr (h.sub r)) (hb.shape r)
  have hs : (∑ r, rowCost false (S r) (B r)) = ∑ r, budget false (B r) := by
    apply Nat.le_antisymm (sum_le_sum hr)
    have ht := hp.edge_charge h hb (edges false)
    have hf := hb.prices (fee false) (singleton false)
    rw [pair_total, Nat.add_mul] at hf
    unfold rowCost budget
    rw [sum_add_distrib, ← sum_filter]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,debit,singleton,Bool.false_eq_true,
      ↓reduceIte] at hf ⊢
    unfold badCount at *
    omega
  calc
    _ = (∑ r, ((if (B r).card = 1 then 4 else pairCode (B r)) +
                       (if ¬Whole (S r) then 2 else 0))) % 4 := by
      refine mod_sum (fun r hmem => ?_)
      exact label_rows _ (mem_allSets _) (hp.admitted r) _ (mem_powerset.mpr (h.sub r))
        (hb.shape r) ((sum_eq_sum_iff_of_le hr).mp hs r hmem)
    _ = _ := by
      have hf := hb.prices pairCode 4
      rw [pairCode_total] at hf
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
      unfold badCount
      omega

end Necessary

theorem defectParity (h : Valid B S E) (hb : Frame B) (hp : Matches S special)
    (he : 8*q + badCount S = 52+9*k) (hk : 12+badCount S = k) :
    2 ∣ badCount S := by
  have hr := tight_row h hb hp he hk
  rw [tight_pair h hb hp he hk] at hr
  omega

end WidthFive
