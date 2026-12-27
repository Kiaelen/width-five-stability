import ZLowerTables
import ZBlock

/-! Blocks keeping track of the number of rows whose support is
not one of the three whole patterns. -/
namespace WidthFive.Build
open Finset

variable {m n q r b u v : ℕ}

def counted (m q b u : ℕ) : Prop :=
  ∃ (B S : Rows m) (E : Ends m q),
    Valid B S E ∧ size B = b ∧ closed S E ∧ badCount S = u

def extraRows (n r v : ℕ) : Prop :=
  ∃ (B S : Rows n) (E : Ends n r),
    Valid B S E ∧ size B = n ∧ closed S E ∧ badCount S = v ∧ sparse B

lemma count_bad (S : Rows m) : badCount S = ∑ r, if ¬ Whole (S r) then (1:ℕ) else 0 := by
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,badCount]

lemma append_bad (S : Rows m) (T : Rows n) :
    badCount (Fin.append S T) = badCount S + badCount T := by
  simp only [count_bad, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem counted.add (h : counted m q b u) (e : extraRows n r v) :
    counted (m+n) (q+r) (b+n) (u+v) := by
  obtain ⟨B,S,E,hv,hb,hc,hu⟩ := h
  obtain ⟨B',S',F,hv',hb',hc',hv₂,hs⟩ := e
  have hc₀ := append_closed hc hc'
  refine ⟨Fin.append B B',Fin.append S S',joinEnds E F,
    ⟨append_free hv.free hs,join_inj hv.inj hv'.inj,?_,?_,?_,closed_c3 hc₀⟩,
    by rw [append_size,hb,hb'],hc₀,by rw [append_bad,hu,hv₂]⟩
  · rintro ⟨i,x⟩
    induction i using Fin.addCases with
    | left j => simpa only [joinL,liftL,Fin.append_left] using hv.fresh (j,x)
    | right j => simpa only [joinR,liftR,Fin.append_right] using hv'.fresh (j,x)
  · intro i x
    induction i using Fin.addCases with
    | left j => simpa only [Fin.append_left,append_occ] using hv.occ j x
    | right j => simpa only [Fin.append_right,append_occ'] using hv'.occ j x
  · intro i
    induction i using Fin.addCases with
    | left j =>
      simp only [joinL,liftL,C2,Fin.append_left]
      intro ne
      exact hv.c2 j (fun he => ne (congrArg (Fin.castAdd n) he))
    | right j =>
      simp only [joinR,liftR,C2,Fin.append_right]
      intro ne
      exact hv'.c2 j (fun he => ne (congrArg (Fin.natAdd m) he))

def backCheck (B S : Rows m) (E : Ends m q) (back : Cell m → Fin q × Bool) : Prop :=
  (∀ a, back (E a) = a ∧ (E a).2 ∈ S (E a).1 ∧ (E a).2 ∉ B (E a).1) ∧
  (∀ r i, i ∈ B r → i ∈ S r) ∧
  (∀ r i, i ∈ S r → i ∉ B r → E (back (r,i)) = (r,i)) ∧
  (∀ i, C2 S (E (i,false)) (E (i,true)))

lemma back_valid (B S : Rows m) (E : Ends m q) (back : Cell m → Fin q × Bool)
    (hf : Free B) (hc : closed S E) (h : backCheck B S E back) : Valid B S E := by
  refine ⟨hf,?_,fun a => (h.1 a).2.2,?_,h.2.2.2,closed_c3 hc⟩
  · intro a b he
    rw [← (h.1 a).1,← (h.1 b).1,he]
  · intro r i
    constructor
    · intro hi
      by_cases hb : i ∈ B r
      · exact Or.inl hb
      · exact Or.inr ⟨_,h.2.2.1 r i hi hb⟩
    · rintro (hb|⟨a,ha⟩)
      · exact h.2.1 r i hb
      · simpa only [ha] using (h.1 a).2.1

lemma free_sparse (B : Rows m) (h : sparse B) : Free B := by
  intro r _ _ i j hij hi hj _ _
  exact hij (h r i j hi hj)

end WidthFive.Build
