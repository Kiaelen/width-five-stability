import ZCharge
namespace WidthFive
open Finset

variable {m k q : ℕ} {B S : Rows m} {E : Ends m q} {p : Sub → ℕ}
  {c z : Sub → ℕ} {w : Sub → Col → ℕ} {d e cap : ℕ}

theorem Valid.support_large (h : Valid B S E) (hb : Frame B) (a : Fin q × Bool) :
    2 ≤ (S (E a).1).card := by
  have hs := hb.shape (E a).1
  have ht := h.sub (E a).1
  have he := h.endpoint a
  have hf := h.fresh a
  have hl : (B (E a).1).card < (S (E a).1).card :=
    card_lt_card ⟨ht, fun hh => hf (hh he)⟩
  omega

theorem Matches.edge_charge (hp : Matches S p) (h : Valid B S E) (hb : Frame B)
    (hpairs : pairBound p w e) :
    q*e ≤ ∑ r, ∑ i ∈ S r \ B r, w (S r) i := by
  have hedges (a : Fin q) (_ : a ∈ (univ : Finset (Fin q))) :
      e ≤ w (S (E (a,false)).1) (E (a,false)).2 +
          w (S (E (a,true)).1) (E (a,true)).2 :=
    (hpairs _ (mem_allSets _) (h.support_large hb (a,false)) (hp.admitted _)
            _ (h.endpoint (a,false))
            _ (mem_allSets _) (h.support_large hb (a,true)) (hp.admitted _)
            _ (h.endpoint (a,true))).resolve_right (not_not.mpr (hp.allowed h hb a))
  have ht := sum_le_sum hedges
  have htotal := h.sum_edges (fun u => w (S u.1) u.2)
  simp only at htotal
  rw [htotal]
  simpa using ht

theorem Matches.z_budget (hp : Matches S p) (hcost : budgetOk p c z cap) :
    (∑ U ∈ subsets 3, freq S U * z U) ≤ ∑ U ∈ subsets 3, z U := by
  apply sum_le_sum
  intro U hU
  rcases hcost.2 U hU with hu|hu
  · simp [hu]
  · rw [← hp U (mem_subsets.mp hU), profile] at hu
    rw [show freq S U = 1 by omega, one_mul]

theorem weighted {B S : Rows (k+10)} {E : Ends (k+10) q}
    (h : Valid B S E) (hb : Frame B) (hp : Matches S p)
    (hcost : budgetOk p c z cap) (hr : rowBound p c z w d) (ht : pairBound p w e) :
    q*e ≤ k*d + cap := by
  have hrows (r : Fin (k+10)) (_ : r ∈ (univ : Finset (Fin (k+10)))) :=
    hr _ (mem_allSets _) (hp.admitted r) (B r) (mem_powerset.mpr (h.sub r)) (hb.shape r)
  have H := sum_le_sum hrows
  rw [sum_add_distrib, charge] at H
  have hE := hp.edge_charge h hb ht
  have hc := hp.z_budget hcost
  have hZ := hcost.1
  have hB := hb.prices c d
  rw [Nat.add_mul] at hB
  omega

theorem Cert.out {k q P K Z W : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}
    (hc : Cert P K Z W) (h : Valid B S E) (hb : Frame B) (hp : Matches S (dig P)) :
    q ≤ k+6 := by
  have := weighted h hb hp hc.1 hc.2.1 hc.2.2
  omega

end WidthFive
