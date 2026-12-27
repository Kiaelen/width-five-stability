import ZRelabel

namespace WidthFive
open Finset
variable {m : ℕ} {S : Rows m}

/-- Triples occurring at least d times. -/
def shadow (S : Rows m) (d : ℕ) : Finset Sub :=
  (subsets 3).filter fun U => d ≤ freq S U

@[simp] theorem mem_shadow {T : Sub} {d : ℕ} :
    T ∈ shadow S d ↔ T.card = 3 ∧ d ≤ freq S T := by simp [shadow]

theorem shadow_card (π : Perm) (S : Rows m) (d : ℕ) :
    (shadow S d).card = (shadow (permRows π S) d).card := by
  apply card_bij (fun T _ => permSet π T)
  · intro T hT
    simpa using hT
  · intro T _ U _ ht
    have h := congrArg (permSet π.symm) ht
    rw [show permSet π.symm (permSet π T) = T from perm_inverse π.symm T,
        show permSet π.symm (permSet π U) = U from perm_inverse π.symm U] at h
    exact h
  · intro U hU
    refine ⟨permSet π.symm U, ?_, perm_inverse π U⟩
    rw [mem_shadow] at hU ⊢
    rw [perm_card, ← perm_freq π S, perm_inverse]
    exact hU

def pureTriples : Finset Sub := (subsets 3).filter fun T => special T = 2

theorem pure_card : pureTriples.card = 6 := by decide +kernel

theorem special_values : ∀ U ∈ subsets 3, special U = 0 ∨ special U = 2 := by
  decide +kernel

theorem Matches.shadow_eq (hp : Matches S special) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 2) :
    shadow S d = pureTriples := by
  ext U
  simp only [mem_shadow, pureTriples, mem_filter, mem_subsets]
  by_cases hU : U.card = 3
  · have hv := special_values U (mem_subsets.mpr hU)
    have hf := hp U hU
    unfold profile at hf
    omega
  · simp [hU]

theorem rich_obstruction (h : 7 ≤ (shadow S 1).card) (π : Perm) :
    ¬Matches (permRows π S) special := by
  intro hp
  rw [shadow_card π, hp.shadow_eq (by decide) (by decide), pure_card] at h
  omega

theorem cover_special (hc : ∀ r : Fin m, ∀ T ∈ (S r).powersetCard 3, special T = 2)
    {π : Perm} (hp : Matches (permRows π S) special) : Matches S special := by
  have hs : shadow S 1 ⊆ pureTriples := by
    intro U hu
    rcases mem_shadow.mp hu with ⟨h3,h1⟩
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (covers S U).card from h1)
    exact mem_filter.mpr ⟨mem_subsets.mpr h3, hc r U
      (mem_powersetCard.mpr ⟨mem_covers.mp hr,h3⟩)⟩
  have htwo : shadow S 2 = pureTriples := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro U hU
      apply hs
      simp only [mem_shadow] at hU ⊢
      omega
    · rw [shadow_card π, hp.shadow_eq (by decide) (by decide)]
  intro U h3
  unfold profile
  rcases special_values U (mem_subsets.mpr h3) with h0|h2
  · have hn : ¬ 1 ≤ freq S U := by
      intro h1
      exact (by omega : special U ≠ 2)
        (mem_filter.mp (hs (mem_shadow.mpr ⟨h3,h1⟩))).2
    omega
  · have hm : U ∈ shadow S 2 := by
      rw [htwo]
      exact mem_filter.mpr ⟨mem_subsets.mpr h3,h2⟩
    have := (mem_shadow.mp hm).2
    omega

end WidthFive
