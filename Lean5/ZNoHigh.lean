import ZHigh
namespace WidthFive
open Finset

variable {m q : ℕ} {B S : Rows m} {E : Ends m q}

theorem Allowed.reverse {p : Sub → ℕ} {R T : Sub} {i j : Col}
    (h : Allowed p R i T j) : Allowed p T j R i := by
  unfold Allowed at *
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl] at h ⊢
    exact fun u ht hr => h u hr ht
  rw [if_neg hij] at h
  rw [if_neg (Ne.symm hij)]
  refine ⟨?_,fun u ht hr huj hui => ?_⟩
  · rcases h.1 with e|e|e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)
  · simpa only [insert_comm j i, or_comm] using h.2 u hr ht hui huj

theorem star_wide_forbidden {o : Col} (he : punctures S = skip o)
    {r s : Fin m} (hr : (S r).card = 4) (hs : 3 ≤ (S s).card)
    (hc : o ∈ S r) (hd : o ∈ S s) {i j : Col}
    (ha : Allowed (profile S) (S r) i (S s) j) : False := by
  have hi : 2 ≤ (S r ∩ S s).card := by
    have h₁ := card_le_five (S r ∪ S s)
    have h₂ := card_union_add_card_inter (S r) (S s)
    omega
  unfold Allowed at ha
  split at ha
  · have hh : (S r ∩ S s).card ≤ 1 := card_le_one.mpr (by
      intro a ha' b hb'
      have x := mem_inter.mp ha'
      have y := mem_inter.mp hb'
      exact (ha a x.1 x.2).trans (ha b y.1 y.2).symm)
    omega
  next hij =>
    have hfree : ∃ u, u ∈ (S r ∩ S s) ∧ u ≠ i ∧ u ≠ j := by
      by_contra! hn
      have hu : S r ∩ S s ⊆ {i,j} := by
        intro t ht
        by_cases hti : t = i
        · simp [hti]
        · simp [hn t ht hti]
      have hEq := eq_of_subset_of_card_le hu
        (show ({i,j} : Sub).card ≤ (S r ∩ S s).card from le_trans
          (le_of_eq (card_eq_two.mpr ⟨i,j,hij,rfl⟩)) hi)
      rcases ha.1 with e|e|e
      · rw [e, inter_self] at hEq
        rw [e, hEq, card_eq_two.mpr ⟨i,j,hij,rfl⟩] at hr
        contradiction
      · exact e (mem_inter.mp (show j ∈ S r ∩ S s by rw [hEq]; simp)).1
      · exact e (mem_inter.mp (show i ∈ S r ∩ S s by rw [hEq]; simp)).2
    have hu : ∃ u, u ∈ (S r ∩ S s) ∧ u ≠ i ∧ u ≠ j ∧ o ∈ ({i,j,u} : Sub) := by
      by_cases h : o = i ∨ o = j
      · obtain ⟨u,hu,hi,hj⟩ := hfree
        refine ⟨u,hu,hi,hj,?_⟩
        rcases h with h | h <;> simp [h]
      · push_neg at h
        exact ⟨o,mem_inter.mpr ⟨hc,hd⟩,h.1,h.2,by simp⟩
    obtain ⟨u,ht,hui,huj,ho⟩ := hu
    have h3 : ({i,j,u} : Sub).card = 3 := by
      simp [hij,Ne.symm hui,Ne.symm huj]
    have hcount := freq_star he h3 ho
    have hcalc := ha.2 u (mem_inter.mp ht).1 (mem_inter.mp ht).2 hui huj
    unfold profile at hcalc
    split at hcalc <;> omega

theorem not_many_wide (h : Valid B S E) (hb : Frame B) (hn : ∀ o : Col, ¬High S o)
    (hl : (Wide S).card = 4) : ∃ r, (S r).card < 3 := by
  by_contra! hs
  have h4 : (punctures S).card = 4 := (punctures_card hn).trans hl
  obtain ⟨o,he⟩ := is_skip h4
  have hh := fun r => common_star hn he (hs r)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (Wide S).card by omega)
  have hw := mem_wide.mp hr
  obtain ⟨i,hi,hnB⟩ := exists_mem_notMem_of_card_lt_card
    (show (B r).card < (S r).card by have := hb.shape r; omega)
  obtain ⟨⟨a,b⟩,ha⟩ := ((h.occ r i).mp hi).resolve_left hnB
  have hp := h.permits hb a
  cases b with
  | false =>
    rw [ha] at hp
    exact star_wide_forbidden he hw (hs _) (hh r) (hh _) hp
  | true =>
    rw [ha] at hp
    exact star_wide_forbidden he hw (hs _) (hh r) (hh _) hp.reverse

theorem no_high_bound {k : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}
    (h : Valid B S E) (hb : Frame B) (hz : size B = k + 20)
    (hn : ∀ o : Col, ¬High S o) : q ≤ k + 6 := by
  have ht := h.size_occ
  by_cases h5 : ∃ r, (S r).card = 5
  · obtain ⟨r,hr⟩ := h5
    have := no_high_five hn hr
    omega
  push_neg at h5
  let tiny := univ.filter fun r => (S r).card < 3
  have hpt (r : Fin (k+10)) (_ : r ∈ (univ : Finset (Fin (k+10)))) :
      (S r).card + (if (S r).card < 3 then 1 else 0) ≤
      3 + (if (S r).card = 4 then 1 else 0) := by
    have h₁ := card_le_five (S r)
    have h₂ := h5 r
    split_ifs <;> omega
  have H := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at H
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    mul_one] at H
  change size S + tiny.card ≤ (k+10)*3 + (Wide S).card at H
  have hw := punctures_small hn
  rw [punctures_card hn] at hw
  by_cases hl : (Wide S).card = 4
  · obtain ⟨r,hr⟩ := not_many_wide h hb hn hl
    have hl' : 0 < tiny.card := card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _,hr⟩⟩
    omega
  · omega

end WidthFive
