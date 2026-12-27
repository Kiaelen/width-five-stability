import ZEdges

namespace WidthFive
open Finset
variable {m q : ℕ} {B S : Rows m} {E : Ends m q}

def skip (o : Col) : Sub := univ.erase o

@[simp] theorem mem_skip {i o : Col} : i ∈ skip o ↔ i ≠ o := by simp [skip]

@[simp] theorem card_skip (o : Col) : (skip o).card = 4 := by
  simp [skip, card_erase_of_mem, Col]

theorem is_skip {t : Sub} (h : t.card = 4) : ∃ o, t = skip o := by
  have ht : t ≠ univ := by rintro rfl; simp [Col] at h
  have hn : ¬ ∀ o : Col, o ∈ t := fun k => ht (eq_univ_of_forall k)
  obtain ⟨o,ho⟩ := not_forall.mp hn
  refine ⟨o, eq_of_subset_of_card_le ?_ (by simp [h])⟩
  intro i hi
  exact mem_skip.mpr (fun he => ho (he ▸ hi))

def High (S : Rows m) (o : Col) : Prop :=
  ∀ U : Sub, U.card = 3 → U ⊆ skip o → 2 ≤ freq S U

def Wide (S : Rows m) : Finset (Fin m) := univ.filter fun r => (S r).card = 4

theorem High.of_rows {o : Col} {r t : Fin m} (hrt : r ≠ t)
    (hr : skip o ⊆ S r) (ht : skip o ⊆ S t) : High S o :=
  fun _ _ h => freq_ge_two hrt (h.trans hr) (h.trans ht)

theorem High.fewer {o : Col} (hn : ¬ High S o) :
    ∃ U : Sub, U.card = 3 ∧ U ⊆ skip o ∧ freq S U ≤ 1 := by
  unfold High at hn
  push_neg at hn
  obtain ⟨U,hu,hs,hf⟩ := hn
  exact ⟨U, hu, hs, by omega⟩

@[simp] theorem mem_wide {r : Fin m} : r ∈ Wide S ↔ (S r).card = 4 := by
  simp [Wide]

theorem no_high_five (hn : ∀ o : Col, ¬High S o)
    {r : Fin m} (hs : (S r).card = 5) : size S ≤ 3*m+2 := by
  have he : S r = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [Col,hs])
  have hb (s : Fin m) (_ : s ∈ (univ : Finset (Fin m))) :
      (S s).card ≤ 3 + if s = r then 2 else 0 := by
    split
    · exact card_le_five _
    · next h =>
      by_contra! hw
      obtain ⟨T,hT,h4⟩ := exists_subset_card_eq (show 4 ≤ (S s).card by omega)
      obtain ⟨o,rfl⟩ := is_skip h4
      exact hn o (High.of_rows h hT (by rw [he]; exact subset_univ _))
  have h := sum_le_sum hb
  rw [sum_add_distrib] at h
  simpa [size, mul_comm] using h

def punctures (S : Rows m) : Finset Col :=
  univ.filter (fun i => skip i ∈ univ.image S)

@[simp] theorem mem_punctures {i : Col} : i ∈ punctures S ↔ ∃ r, S r = skip i := by
  simp [punctures]

theorem skip_inj : Function.Injective skip := by
  intro i j h
  by_contra hij
  have h' := mem_skip.mpr hij
  rw [← h] at h'
  exact (mem_skip.mp h') rfl

theorem punctures_card (hn : ∀ o : Col, ¬High S o) :
    (punctures S).card = (Wide S).card := by
  have hi : Set.InjOn S (Wide S : Set (Fin m)) := by
    intro r hr s hs hrs
    obtain ⟨o,he⟩ := is_skip (mem_wide.mp hr)
    by_contra hne
    exact hn o (High.of_rows hne (le_of_eq he.symm) (le_of_eq (he.symm.trans hrs)))
  have heq : (punctures S).image skip = (Wide S).image S := by
    ext T
    simp only [mem_image, mem_punctures, mem_wide]
    constructor
    · rintro ⟨i,⟨r,hr⟩,rfl⟩
      exact ⟨r,by simp [hr],hr⟩
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨o,he⟩ := is_skip hr
      exact ⟨o,⟨r,he⟩,he.symm⟩
  calc
    _ = ((punctures S).image skip).card := (card_image_of_injective _ skip_inj).symm
    _ = ((Wide S).image S).card := by rw [heq]
    _ = _ := card_image_of_injOn hi

theorem punctures_small (hn : ∀ o : Col, ¬High S o) :
    (punctures S).card ≤ 4 := by
  by_cases h : (punctures S).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨r,hr⟩ := mem_punctures.mp hi
    obtain ⟨U,hU,hu,hf⟩ := High.fewer (hn i)
    have hlt : U.card < (skip i).card := by simp [hU]
    obtain ⟨o,ho,ho'⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hnot : o ∉ punctures S := by
      intro hp
      obtain ⟨t,ht⟩ := mem_punctures.mp hp
      have hrt : r ≠ t := by
        rintro rfl
        exact (mem_skip.mp ho) (skip_inj (ht.symm.trans hr))
      have hsub : U ⊆ skip o := by
        intro j hj
        exact mem_skip.mpr (fun h => ho' (h ▸ hj))
      rw [← hr] at hu
      rw [← ht] at hsub
      have := freq_ge_two hrt hu hsub
      omega
    have hh : punctures S ⊆ skip o := fun j hj => mem_skip.mpr (fun h => hnot (h ▸ hj))
    simpa using card_le_card hh
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem freq_star {o : Col} (he : punctures S = skip o)
    {U : Sub} (hu : U.card = 3) (ho : o ∈ U) : 2 ≤ freq S U := by
  have hco : (univ \ U).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [Col, hu]
  obtain ⟨i,j,hij,hh⟩ := card_eq_two.mp hco
  have hn (p : Col) (hp : p ∈ ({i,j} : Sub)) : ∃ r, S r = skip p ∧ U ⊆ S r := by
    rw [← hh] at hp
    have hu' := (mem_sdiff.mp hp).2
    have hmem : p ∈ punctures S := by
      rw [he, mem_skip]
      rintro rfl
      exact hu' ho
    obtain ⟨r,hr⟩ := mem_punctures.mp hmem
    refine ⟨r,hr,?_⟩
    rw [hr]
    exact fun k hk => mem_skip.mpr (fun h => hu' (h ▸ hk))
  obtain ⟨r,hr,hs⟩ := hn i (by simp)
  obtain ⟨t,ht,hu⟩ := hn j (by simp)
  apply freq_ge_two _ hs hu
  rintro rfl
  exact hij (skip_inj (hr.symm.trans ht))

theorem common_star (hn : ∀ i : Col, ¬High S i) {o : Col}
    (he : punctures S = skip o) {s : Fin m} (hs : 3 ≤ (S s).card) : o ∈ S s := by
  by_contra ho
  obtain ⟨U,hsub,h3⟩ := exists_subset_card_eq hs
  obtain ⟨i,hi,hni⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < (skip o).card by simp [h3])
  obtain ⟨r,hr⟩ := mem_punctures.mp (show i ∈ punctures S by rw [he]; exact hi)
  have hor : o ∈ S r := by rw [hr, mem_skip]; exact Ne.symm (mem_skip.mp hi)
  have hsr : s ≠ r := by rintro rfl; exact ho hor
  have hu : U ⊆ skip i := fun k hk => mem_skip.mpr (fun h => hni (h ▸ hk))
  apply hn i
  intro T ht hts
  by_cases hh : o ∈ T
  · exact freq_star he ht hh
  have hm : o ∈ skip i := by rw [← hr]; exact hor
  have hs3 : ((skip i).erase o).card = 3 := by simp [card_erase_of_mem hm]
  have hx : U = (skip i).erase o := by
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro j hj
    exact mem_erase.mpr ⟨fun h => ho (h ▸ hsub hj), hu hj⟩
  have hy : T = (skip i).erase o := by
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro j hj
    exact mem_erase.mpr ⟨fun h => hh (h ▸ hj), hts hj⟩
  rw [hy, ← hx]
  exact freq_ge_two hsr hsub (by rw [hr]; exact hu)

end WidthFive
