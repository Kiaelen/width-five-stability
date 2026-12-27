import ZSharp

/-!
# Refined joint stability and the finite matching test

With R irregular rows, J pairs with an occupied opposite corner and K
nonstandard pairs, the inequalities proved here are

    3R - Δ ≤ J,     2K - J ≤ Δ + R,     K - J ≤ 2R,     4R ≤ Δ + J + K.

They are stated without subtraction, since the counts are naturals.
The local matching criterion is necessary and sufficient once the triple
profile has been fixed and the endpoints cover the prescribed free cells.
-/

namespace WidthFive
open Finset

set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 850

variable {m q : ℕ}

namespace Block

def lowerPrice (T : Sub) (i : Col) : ℕ :=
  w8 T i - (if ¬Whole T ∧ T.card = 3 then 1 else 0)

def upperPrice (T : Sub) (i : Col) : ℕ :=
  w8 T i + (if Whole T then 0 else if T.card = 3 then 1 else 2)

theorem refined_rows : ∀ T ∈ allSets, Admitted special T →
    ∀ b ∈ T.powerset, b.card = 1 ∨ b.card = 2 →
      (∑ i ∈ T \ b, lowerPrice T i) + (if ¬Whole T then 3 else 0) ≤
        (if b.card = 1 then 9 else fee8 b) ∧
      (∑ i ∈ T \ b, upperPrice T i) ≤
        (if b.card = 1 then 9 else fee8 b) + (if ¬Whole T then 1 else 0) :=
  by decide +kernel

theorem refined_edges : ∀ T ∈ allSets, 2 ≤ T.card → Admitted special T → ∀ i ∈ T,
    ∀ U ∈ allSets, 2 ≤ U.card → Admitted special U → ∀ j ∈ U,
      (8 ≤ lowerPrice T i + lowerPrice U j + (if Corner T i U j then 1 else 0) ∧
       8 + (if ¬Channel T i U j then 2 else 0) ≤
         upperPrice T i + upperPrice U j + (if Corner T i U j then 1 else 0)) ∨
       ¬Allowed special T i U j :=
  by decide +kernel

theorem refined_bounds {k : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}
    (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    8*q + 3*badCount S ≤ 52 + 9*k + badPairs S E ∧
    8*q + 2*outside S E ≤ 52 + 9*k + badCount S + badPairs S E := by
  have rows (r : Fin (k+10)) :=
    refined_rows _ (mem_allSets _) (hp.admitted r) (B r) (mem_powerset.mpr (h.sub r)) (hb.shape r)
  have edges (a : Fin q) :=
    (refined_edges _ (mem_allSets _) (h.support_large hb (a,false)) (hp.admitted _)
            _ (h.endpoint (a,false))
            _ (mem_allSets _) (h.support_large hb (a,true)) (hp.admitted _)
            _ (h.endpoint (a,true))).resolve_right (not_not.mpr (hp.allowed h hb a))
  have hr₁ := sum_le_sum (s := univ) (fun r _ => (rows r).1)
  have hr₂ := sum_le_sum (s := univ) (fun r _ => (rows r).2)
  have he₁ := sum_le_sum (s := univ) (fun a _ => (edges a).1)
  have he₂ := sum_le_sum (s := univ) (fun a _ => (edges a).2)
  have h₁ := h.sum_edges (fun u => lowerPrice (S u.1) u.2)
  have h₂ := h.sum_edges (fun u => upperPrice (S u.1) u.2)
  simp only at h₁ h₂
  have hf := hb.prices fee8 9
  rw [fee8_total] at hf
  rw [sum_add_distrib, h₁, ← sum_filter] at hr₁
  rw [sum_add_distrib, ← sum_filter, h₂] at hr₂
  rw [sum_add_distrib, ← sum_filter] at he₁
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at he₂
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,Fintype.card_fin]
    at hr₁ hr₂ he₁ he₂
  unfold badCount badPairs outside
  omega

def irregularPrice (T : Sub) (_i : Col) : ℕ := if ¬Whole T then 1 else 0

theorem irregular_rows : ∀ T ∈ allSets, Admitted special T →
    ∀ b ∈ T.powerset, b.card = 1 ∨ b.card = 2 →
      (∑ i ∈ T \ b, irregularPrice T i) ≤ (if ¬Whole T then 2 else 0) :=
  by decide +kernel

theorem irregular_edges : ∀ T ∈ allSets, 2 ≤ T.card → Admitted special T → ∀ i ∈ T,
    ∀ U ∈ allSets, 2 ≤ U.card → Admitted special U → ∀ j ∈ U,
      ((if ¬Channel T i U j then 1 else 0) ≤
        irregularPrice T i + irregularPrice U j + (if Corner T i U j then 1 else 0)) ∨
       ¬Allowed special T i U j :=
  by decide +kernel

theorem irregular_bound {B S : Rows m} {E : Ends m q}
    (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    outside S E ≤ 2*badCount S + badPairs S E := by
  have rows (r : Fin m) (_ : r ∈ (univ : Finset (Fin m))) :=
    irregular_rows _ (mem_allSets _) (hp.admitted r) (B r) (mem_powerset.mpr (h.sub r)) (hb.shape r)
  have edges (a : Fin q) (_ : a ∈ (univ : Finset (Fin q))) :=
    (irregular_edges _ (mem_allSets _) (h.support_large hb (a,false)) (hp.admitted _)
            _ (h.endpoint (a,false))
            _ (mem_allSets _) (h.support_large hb (a,true)) (hp.admitted _)
            _ (h.endpoint (a,true))).resolve_right (not_not.mpr (hp.allowed h hb a))
  have hr := sum_le_sum rows
  have he := sum_le_sum edges
  have hs := h.sum_edges (fun u => irregularPrice (S u.1) u.2)
  simp only at hs
  rw [hs, ← sum_filter] at hr
  rw [sum_add_distrib, ← sum_filter, ← sum_filter] at he
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hr he
  unfold outside badCount badPairs
  omega

def shortPrice (T : Sub) (i : Col) : ℕ :=
  if Whole T then w8 T i else if T.card = 3 then 2 else 5

theorem short_rows : ∀ T ∈ allSets, Admitted special T →
    ∀ b ∈ T.powerset, b.card = 1 ∨ b.card = 2 →
      (∑ i ∈ T \ b, shortPrice T i) + (if ¬Whole T then 4 else 0) ≤
        (if b.card = 1 then 9 else fee8 b) :=
  by decide +kernel

theorem short_edges : ∀ T ∈ allSets, 2 ≤ T.card → Admitted special T → ∀ i ∈ T,
    ∀ U ∈ allSets, 2 ≤ U.card → Admitted special U → ∀ j ∈ U,
      (8 ≤ shortPrice T i + shortPrice U j +
        (if Corner T i U j then 1 else 0) + (if ¬Channel T i U j then 1 else 0)) ∨
       ¬Allowed special T i U j :=
  by decide +kernel

theorem short_bound {k : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}
    (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    8*q + 4*badCount S ≤ 52 + 9*k + badPairs S E + outside S E := by
  have rows (r : Fin (k+10)) (_ : r ∈ (univ : Finset (Fin (k+10)))) :=
    short_rows _ (mem_allSets _) (hp.admitted r) (B r) (mem_powerset.mpr (h.sub r)) (hb.shape r)
  have edges (a : Fin q) (_ : a ∈ (univ : Finset (Fin q))) :=
    (short_edges _ (mem_allSets _) (h.support_large hb (a,false)) (hp.admitted _)
            _ (h.endpoint (a,false))
            _ (mem_allSets _) (h.support_large hb (a,true)) (hp.admitted _)
            _ (h.endpoint (a,true))).resolve_right (not_not.mpr (hp.allowed h hb a))
  have hr := sum_le_sum rows
  have he := sum_le_sum edges
  have hs := h.sum_edges (fun u => shortPrice (S u.1) u.2)
  simp only at hs
  have hf := hb.prices fee8 9
  rw [fee8_total] at hf
  rw [sum_add_distrib, hs, ← sum_filter] at hr
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at he
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,Fintype.card_fin] at hr he
  unfold outside badCount badPairs
  omega

end Block

/-- The sharp linear trade-offs for all grids above the partition threshold. -/
theorem refined_stability {B S : Rows m} {E : Ends m q}
    (hm : 10 ≤ m) (hb : MaximumBase B) (h : Valid B S E) (hq : m < q+4) :
    ∃ π : Perm, Matches (permRows π S) special ∧ Build.covered (permRows π S) ∧
      8*q + badCount (permRows π S) + 38 ≤ 9*m ∧
      8*q + 3*badCount (permRows π S) + 38 ≤ 9*m + badPairs S E ∧
      badPairs S E ≤ outside (permRows π S) (permEnds π E) ∧
      outside (permRows π S) (permEnds π E) ≤ 2*badCount (permRows π S) + badPairs S E ∧
      8*q + 4*badCount (permRows π S) + 38 ≤
        9*m + badPairs S E + outside (permRows π S) (permEnds π E) ∧
      8*q + 2*outside (permRows π S) (permEnds π E) + 38 ≤
        9*m + badCount (permRows π S) + badPairs S E := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hk
  subst m
  obtain ⟨π,hp,hc,hr,_,hj,_⟩ := full_channels hm hb h hq
  obtain ⟨h₁,h₂⟩ := Block.refined_bounds (h.permute π) (h.permutedFrame hb.size_eq π) hp
  have h₃ := Block.irregular_bound (h.permute π) (h.permutedFrame hb.size_eq π) hp
  have h₄ := Block.short_bound (h.permute π) (h.permutedFrame hb.size_eq π) hp
  rw [perm_badPairs] at h₁ h₂ h₃ h₄
  exact ⟨π,hp,hc,hr,by omega,hj,h₃,by omega,by omega⟩

/-- Local test on the two occupied supports and endpoint columns. -/
def LocalPair (T : Sub) (i : Col) (U : Sub) (j : Col) : Prop :=
  if i = j then ∀ u : Col, u ∈ T → u ∈ U → u = i
  else (j ∉ T ∨ i ∉ U) ∧
    ∀ u : Col, u ∈ T → u ∈ U → u ≠ i → u ≠ j → special {i,j,u} = 0

instance (T : Sub) (i : Col) (U : Sub) (j : Col) :
    Decidable (LocalPair T i U j) := by
  unfold LocalPair
  by_cases hij : i = j
  · rw [if_pos hij]
    infer_instance
  · rw [if_neg hij]
    infer_instance

theorem Valid.local_pair {B S : Rows m} {E : Ends m q}
    (h : Valid B S E) (hb : Frame B) (hp : Matches S special) (a : Fin q) :
    LocalPair (S (E (a,false)).1) (E (a,false)).2 (S (E (a,true)).1) (E (a,true)).2 := by
  have hh := hp.allowed h hb a
  have hc := h.c2 a
  have hi := h.fresh (a,false)
  have hj := h.fresh (a,true)
  generalize E (a,false) = l at *
  generalize E (a,true) = v at *
  rcases l with ⟨r,i⟩
  rcases v with ⟨s,j⟩
  simp only [C2,Allowed,LocalPair] at hh hc hi hj ⊢
  by_cases hij : i = j
  · rw [if_pos hij] at hh ⊢
    exact hh
  rw [if_neg hij] at hh ⊢
  have hz (u : Col) (hur : u ∈ S r) (hus : u ∈ S s) (hui : u ≠ i) (huj : u ≠ j) :
      special {i,j,u} = 0 := by
    have he := hh.2 u hur hus hui huj
    have hv := special_values {i,j,u}
      (mem_subsets.mpr (by simp [hij, Ne.symm hui, Ne.symm huj]))
    split at he <;> omega
  refine ⟨?_,hz⟩
  by_cases hjs : j ∈ S r
  · right
    intro his
    by_cases hrs : r = s
    · subst s
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (B r).card from by have := hb.shape r; omega)
      have hur := h.sub r hu
      have hui : u ≠ i := by intro he; exact hi (he ▸ hu)
      have huj : u ≠ j := by intro he; exact hj (he ▸ hu)
      have hzero := hz u hur hur hui huj
      have hf : 0 < freq S {i,j,u} :=
        freq_pos (r := r) (by simp [insert_subset_iff,singleton_subset_iff,his,hjs,hur])
      have he := hp {i,j,u} (by simp [hij, Ne.symm hui, Ne.symm huj])
      unfold profile at he
      omega
    exact hc hrs hij hjs his
  exact Or.inl hjs

theorem LocalPair.valid {S : Rows m} {p v : Cell m} (hp : Matches S special)
    (h : LocalPair (S p.1) p.2 (S v.1) v.2) : C2 S p v ∧ C3 S p v := by
  rcases p with ⟨r,i⟩
  rcases v with ⟨s,j⟩
  simp only [C2,C3,LocalPair] at h ⊢
  constructor
  · intro _ hij hj hi
    rw [if_neg hij] at h
    exact h.1.elim (fun hn => hn hj) (fun hn => hn hi)
  · intro t _ _ u hui huj hut hit hjt hur hus
    by_cases hij : i = j
    · rw [if_pos hij] at h
      exact hui (h u hur hus)
    rw [if_neg hij] at h
    have hz := h.2 u hur hus hui huj
    have hf : 0 < freq S {i,j,u} :=
      freq_pos (r := t) (by simp [insert_subset_iff,singleton_subset_iff,hit,hjt,hut])
    have he := hp {i,j,u} (by simp [hij, Ne.symm hui, Ne.symm huj])
    unfold profile at he
    omega

/-- Given the row data, any matching passing the local test works. -/
theorem matching_iff {B S : Rows m} {E : Ends m q}
    (hf : Free B) (hb : Frame B) (hp : Matches S special) (hinj : Function.Injective E)
    (fresh : ∀ a, (E a).2 ∉ B (E a).1)
    (occ : ∀ r i, i ∈ S r ↔ i ∈ B r ∨ ∃ a, E a = (r, i)) :
    Valid B S E ↔ ∀ a : Fin q, LocalPair (S (E (a,false)).1) (E (a,false)).2
                                         (S (E (a,true)).1) (E (a,true)).2 := by
  constructor
  · exact fun h => h.local_pair hb hp
  · intro h
    have he (a : Fin q) := LocalPair.valid (p := E (a,false)) (v := E (a,true)) hp (h a)
    exact ⟨hf,hinj,fresh,occ,fun a => (he a).1,fun a => (he a).2⟩

/-- On whole rows the only additional pairs join the two side supports
and have at least one endpoint in the singleton column. -/
theorem whole_matching : ∀ T ∈ allSets, Whole T → ∀ i ∈ T,
    ∀ U ∈ allSets, Whole U → ∀ j ∈ U,
      LocalPair T i U j ↔ Channel T i U j ∨
        ((T = {0,1,4} ∧ U = {2,3,4} ∨ T = {2,3,4} ∧ U = {0,1,4}) ∧
         (i = center ∨ j = center)) :=
  by decide +kernel

end WidthFive

#print axioms WidthFive.refined_stability
#print axioms WidthFive.matching_iff
#print axioms WidthFive.whole_matching
