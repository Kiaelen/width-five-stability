import ZEdges

namespace WidthFive
open Finset

def mask (U : Sub) : ℕ := ∑ i ∈ U, 2 ^ i.val

def dig (num : ℕ) (U : Sub) : ℕ := (num >>> (4 * mask U)) % 16

def weight (num : ℕ) (U : Sub) (i : Col) : ℕ :=
  (num >>> (4 * (5 * mask U + i.val))) % 16

/-- The exceptional partition has blocks {0,1}, {2,3}, {4}. -/
def special : Sub → ℕ := dig 10384593717220771137670393544835072

def Matches {m : ℕ} (S : Rows m) (p : Sub → ℕ) : Prop :=
  ∀ U : Sub, U.card = 3 → profile S U = p U

def Admitted (p : Sub → ℕ) (R : Sub) : Prop :=
  ∀ T ∈ R.powersetCard 3, p T ≠ 0

instance (p : Sub → ℕ) (R : Sub) : Decidable (Admitted p R) := by
  unfold Admitted
  infer_instance

instance (p : Sub → ℕ) (R : Sub) (i : Col) (T : Sub) (j : Col) :
    Decidable (Allowed p R i T j) := by
  unfold Allowed
  by_cases hij : i = j
  · rw [if_pos hij]
    infer_instance
  · rw [if_neg hij]
    infer_instance

variable {m q : ℕ} {B S : Rows m} {E : Ends m q} {p : Sub → ℕ}

theorem Matches.admitted (hp : Matches S p) (r : Fin m) : Admitted p (S r) := by
  intro T hT
  rcases mem_powersetCard.mp hT with ⟨hs,h3⟩
  rw [← hp T h3, profile]
  have := freq_pos hs
  omega

theorem Matches.allowed (hp : Matches S p) (h : Valid B S E) (hb : Frame B) (a : Fin q) :
    Allowed p (S (E (a,false)).1) (E (a,false)).2
              (S (E (a,true)).1) (E (a,true)).2 := by
  have H := h.permits hb a
  generalize E (a,false) = l at *
  generalize E (a,true) = t at *
  rcases l with ⟨r,i⟩
  rcases t with ⟨s,j⟩
  simp only [Allowed] at H ⊢
  split at H
  · next hij => rw [if_pos hij]; exact H
  · next hij =>
    rw [if_neg hij]
    refine ⟨H.1, fun u hu hv hui huj => ?_⟩
    rw [← hp _ (by simp [hij, Ne.symm hui, Ne.symm huj])]
    exact H.2 u hu hv hui huj

end WidthFive
