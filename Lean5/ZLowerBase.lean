import ZDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! A certificate for a block of rows that remains valid when more
blocks are added. All occupied rows lie in one of three templates. A
third row witnessing C3 would have to lie in none of them. -/

namespace WidthFive.Build
open Finset

def pattern (j : Fin 3) : Finset Col :=
  if j = 0 then {0,1,2,3} else if j = 1 then {0,1,4} else {2,3,4}

variable {m n q r b : ℕ}

def sparse (B : Rows m) : Prop :=
  ∀ i : Fin m, ∀ x y : Col, x ∈ B i → y ∈ B i → x = y

def covered (S : Rows m) : Prop :=
  ∀ i, ∃ j : Fin 3, ∀ x : Col, x ∈ S i → x ∈ pattern j

def safe (S : Rows m) (p q : Cell m) : Prop :=
  ∀ x : Col, x ≠ p.2 → x ≠ q.2 → x ∈ S p.1 → x ∈ S q.1 →
    ∀ j, x ∈ pattern j → p.2 ∈ pattern j → q.2 ∈ pattern j → False

def closed (S : Rows m) (E : Ends m q) : Prop :=
  covered S ∧ ∀ i, safe S (E (i,false)) (E (i,true))

theorem closed_c3 {S : Rows m} {E : Ends m q} (h : closed S E) (i) :
    C3 S (E (i,false)) (E (i,true)) := by
  intro t _ _ x hp hq hx h₁ h₂ h₃ h₄
  obtain ⟨j,hj⟩ := h.1 t
  exact h.2 i x hp hq h₃ h₄ j (hj _ hx) (hj _ h₁) (hj _ h₂)

def block (m q b : ℕ) : Prop :=
  ∃ (B S : Rows m) (E : Ends m q), Valid B S E ∧ size B = b ∧ closed S E

def extension (m q : ℕ) : Prop :=
  ∃ (B S : Rows m) (E : Ends m q), Valid B S E ∧ size B = m ∧ closed S E ∧ sparse B

def liftL (n : ℕ) (z : Cell m) : Cell (m+n) := (Fin.castAdd n z.1, z.2)
def liftR (m : ℕ) (z : Cell n) : Cell (m+n) := (Fin.natAdd m z.1, z.2)
def joinEnds (E : Ends m q) (F : Ends n r) : Ends (m+n) (q+r) :=
  fun a => Fin.append (fun i => liftL n (E (i,a.2))) (fun j => liftR m (F (j,a.2))) a.1

@[simp] lemma joinL (E : Ends m q) (F : Ends n r) (i : Fin q) (x : Bool) :
    joinEnds E F (Fin.castAdd r i,x) = liftL n (E (i,x)) := by simp [joinEnds]

@[simp] lemma joinR (E : Ends m q) (F : Ends n r) (i : Fin r) (x : Bool) :
    joinEnds E F (Fin.natAdd q i,x) = liftR m (F (i,x)) := by simp [joinEnds]

lemma liftL_inj (n : ℕ) : Function.Injective (@liftL m n) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  simp only [liftL,Prod.mk.injEq] at h
  have h₁ : i = j := Fin.ext (congrArg (@Fin.val (m+n)) h.1)
  exact Prod.ext h₁ h.2

lemma liftR_inj (m : ℕ) : Function.Injective (@liftR n m) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  simp only [liftR,Prod.mk.injEq] at h
  have h₁ : i = j := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h.1))
  exact Prod.ext h₁ h.2

lemma lift_ne (u : Cell m) (v : Cell n) : liftL n u ≠ liftR m v := by
  intro he
  have h : u.1.val = m + v.1.val := congrArg (fun z : Cell (m+n) => z.1.val) he
  omega

lemma join_inj {E : Ends m q} {F : Ends n r} (he : Function.Injective E)
    (hf : Function.Injective F) : Function.Injective (joinEnds E F) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [joinL,joinR] at h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (he (liftL_inj n h))
    rfl
  · exact (lift_ne _ _ h).elim
  · exact (lift_ne _ _ h.symm).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hf (liftR_inj m h))
    rfl

lemma append_size (B : Rows m) (B' : Rows n) :
    size (Fin.append B B') = size B + size B' := by
  simp only [size,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

lemma append_free {B : Rows m} {B' : Rows n} (h : Free B) (hs : sparse B') :
    Free (Fin.append B B') := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right]
  · intro ne
    exact h _ _ (fun e => ne (congrArg (Fin.castAdd n) e))
  · intro _ x y hxy _ _ hx hy
    exact hxy (hs _ x y hx hy)
  · intro _ x y hxy hx hy _ _
    exact hxy (hs _ x y hx hy)
  · intro _ x y hxy hx hy _ _
    exact hxy (hs _ x y hx hy)

lemma append_closed {S : Rows m} {S' : Rows n} {E : Ends m q} {F : Ends n r}
    (h : closed S E) (h' : closed S' F) :
    closed (Fin.append S S') (joinEnds E F) := by
  constructor
  · intro i
    induction i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using h.1 j
    | right j => simpa only [Fin.append_right] using h'.1 j
  · intro i
    induction i using Fin.addCases with
    | left j => simpa only [joinL,liftL,safe,Fin.append_left] using h.2 j
    | right j => simpa only [joinR,liftR,safe,Fin.append_right] using h'.2 j

lemma append_occ (E : Ends m q) (F : Ends n r) (i : Fin m) (x : Col) :
    (∃ a, joinEnds E F a = (Fin.castAdd n i,x)) ↔ ∃ a, E a = (i,x) := by
  constructor
  · rintro ⟨⟨j,y⟩,hj⟩
    induction j using Fin.addCases with
    | left k =>
      rw [joinL] at hj
      exact ⟨_,liftL_inj n hj⟩
    | right k =>
      rw [joinR] at hj
      exact (lift_ne (i,x) _ hj.symm).elim
  · rintro ⟨⟨j,y⟩,hj⟩
    exact ⟨(Fin.castAdd r j,y),by rw [joinL,hj]; rfl⟩

lemma append_occ' (E : Ends m q) (F : Ends n r) (i : Fin n) (x : Col) :
    (∃ a, joinEnds E F a = (Fin.natAdd m i,x)) ↔ ∃ a, F a = (i,x) := by
  constructor
  · rintro ⟨⟨j,y⟩,hj⟩
    induction j using Fin.addCases with
    | left k =>
      rw [joinL] at hj
      exact (lift_ne _ (i,x) hj).elim
    | right k =>
      rw [joinR] at hj
      exact ⟨_,liftR_inj m hj⟩
  · rintro ⟨⟨j,y⟩,hj⟩
    exact ⟨(Fin.natAdd q j,y),by rw [joinR,hj]; rfl⟩

theorem add (h : block m q b) (e : extension n r) : block (m+n) (q+r) (b+n) := by
  obtain ⟨B,S,E,hv,hb,hc⟩ := h
  obtain ⟨B',S',F,hv',hb',hc',hs⟩ := e
  have hc₀ := append_closed hc hc'
  refine ⟨Fin.append B B',Fin.append S S',joinEnds E F,
    ⟨append_free hv.free hs,join_inj hv.inj hv'.inj,?_,?_,?_,closed_c3 hc₀⟩,
    by rw [append_size,hb,hb'],hc₀⟩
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

end WidthFive.Build
