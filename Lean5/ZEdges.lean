import ZFrame

namespace WidthFive
open Finset

variable {m q : ℕ} {B S : Rows m} {E : Ends m q}

theorem Valid.sub (h : Valid B S E) (r : Fin m) : B r ⊆ S r :=
  fun _ hb => (h.occ _ _).mpr (Or.inl hb)

theorem Valid.endpoint (h : Valid B S E) (a : Fin q × Bool) :
    (E a).2 ∈ S (E a).1 :=
  (h.occ _ _).mpr (Or.inr ⟨a, rfl⟩)

theorem Valid.sum_edges (h : Valid B S E) (f : Cell m → ℕ) :
    (∑ r, ∑ i ∈ S r \ B r, f (r, i)) =
    ∑ a : Fin q, (f (E (a, false)) + f (E (a, true))) := by
  have him : (univ.image E) = univ.filter (fun x : Cell m => x.2 ∈ S x.1 \ B x.1) := by
    ext ⟨r, i⟩
    simp only [mem_image, mem_univ, true_and, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨a, he⟩
      have hf := h.fresh a
      have hi := h.endpoint a
      rw [he] at hf hi
      exact ⟨hi, hf⟩
    · exact fun hi => ((h.occ r i).mp hi.1).resolve_left hi.2
  have ht := sum_image (s := univ) (f := f) h.inj.injOn
  rw [him, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type] at ht
  have hrow (r : Fin m) :
      (∑ i ∈ S r \ B r, f (r, i)) =
      ∑ i : Col, if i ∈ S r \ B r then f (r, i) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [hrow]
  simpa [Fintype.sum_bool, add_comm] using ht

theorem Valid.size_occ (h : Valid B S E) : size S = size B + 2*q := by
  have ha (r : Fin m) : (S r).card = (B r).card + (S r \ B r).card := by
    rw [card_sdiff_of_subset (h.sub r)]
    have := card_le_card (h.sub r)
    omega
  have ht := h.sum_edges (fun _ => 1)
  simp [mul_comm] at ht
  unfold size
  simp_rw [ha, sum_add_distrib]
  rw [ht, Nat.mul_comm q]

def profile (S : Rows m) (U : Sub) : ℕ := min 2 (freq S U)

def Allowed (p : Sub → ℕ) (R : Sub) (i : Col) (T : Sub) (j : Col) : Prop :=
  if i = j then ∀ u : Col, u ∈ R → u ∈ T → u = i
  else (R = T ∨ j ∉ R ∨ i ∉ T) ∧
    ∀ u : Col, u ∈ R → u ∈ T → u ≠ i → u ≠ j →
      p {i,j,u} = if j ∈ R ∨ i ∈ T then 1 else 0

theorem Valid.permits (h : Valid B S E) (hb : Frame B) (a : Fin q) :
    Allowed (profile S) (S (E (a,false)).1) (E (a,false)).2
                          (S (E (a,true)).1) (E (a,true)).2 := by
  have f := h.fresh (a,false)
  have g := h.fresh (a,true)
  have x := h.endpoint (a,false)
  have y := h.endpoint (a,true)
  have c := h.c2 a
  have d := h.c3 a
  generalize E (a,false) = p at *
  generalize E (a,true) = v at *
  rcases p with ⟨r,i⟩
  rcases v with ⟨s,j⟩
  simp only [C2,C3,Allowed] at *
  split
  · next hij =>
    subst j
    intro u hr hs
    by_contra hui
    have hp : freq B {i,u} = 1 :=
      hb.unit _ (card_eq_two.mpr ⟨i,u,Ne.symm hui,rfl⟩)
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (covers B {i,u}).card from by
      unfold freq at hp; omega)
    simp only [mem_covers, insert_subset_iff, singleton_subset_iff] at ht
    have htr : t ≠ r := by rintro rfl; exact f ht.1
    have hts : t ≠ s := by rintro rfl; exact g ht.1
    exact d t htr hts u hui hui (h.sub t ht.2) (h.sub t ht.1) (h.sub t ht.1) hr hs
  · next hij =>
    constructor
    · by_cases hs : r = s
      · exact Or.inl (congrArg S hs)
      · by_cases hj : j ∈ S r
        · exact Or.inr (Or.inr (c hs hij hj))
        · exact Or.inr (Or.inl hj)
    intro u hr hs hui huj
    have ha (t : Fin m) (ht : t ∈ covers S {i,j,u}) : t = r ∨ t = s := by
      simp only [mem_covers, insert_subset_iff, singleton_subset_iff] at ht
      by_contra! hf
      exact d t hf.1 hf.2 u hui huj ht.2.2 ht.1 ht.2.1 hr hs
    have hcnt : freq S {i,j,u} ≤ 1 := by
      apply card_le_one.mpr
      intro l hl t ht
      rcases ha l hl with rfl|rfl <;> rcases ha t ht with rfl|rfl <;> try rfl
      all_goals
        simp only [mem_covers, insert_subset_iff, singleton_subset_iff] at hl ht
        by_contra hne
        first | exact c hne hij hl.2.1 ht.1 | exact c (Ne.symm hne) hij ht.2.1 hl.1
    unfold profile
    split
    · next hu =>
      have hc : 0 < freq S {i,j,u} := by
        rcases hu with hj|hi
        · apply freq_pos (r := r)
          simp [insert_subset_iff, singleton_subset_iff, x,hj,hr]
        · apply freq_pos (r := s)
          simp [insert_subset_iff, singleton_subset_iff, hi,y,hs]
      omega
    · next hu =>
      have hc : ¬ 0 < freq S {i,j,u} := by
        intro hpos
        obtain ⟨t,ht⟩ := card_pos.mp hpos
        have hts := ha t ht
        simp only [mem_covers, insert_subset_iff, singleton_subset_iff] at ht
        rcases hts with rfl|rfl
        · exact hu (Or.inl ht.2.1)
        · exact hu (Or.inr ht.1)
      omega

end WidthFive
