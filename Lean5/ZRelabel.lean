import ZHigh
import ZDual

namespace WidthFive
open Finset

abbrev Perm := Equiv.Perm Col

def permSet (π : Perm) (U : Sub) : Sub := U.map π.toEmbedding
def permRows {m : ℕ} (π : Perm) (S : Rows m) : Rows m := fun r => permSet π (S r)
def permCell {m : ℕ} (π : Perm) (u : Cell m) : Cell m := (u.1,π u.2)
def permEnds {m q : ℕ} (π : Perm) (E : Ends m q) : Ends m q := fun a => permCell π (E a)

@[simp] theorem perm_mem {π : Perm} {U : Sub} {i : Col} :
    π i ∈ permSet π U ↔ i ∈ U := by
  unfold permSet
  rw [mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    exact (π.injective he) ▸ hx
  · intro hi
    exact ⟨i,hi,rfl⟩

@[simp] theorem perm_card (π : Perm) (U : Sub) : (permSet π U).card = U.card :=
  card_map _

@[simp] theorem perm_subset {π : Perm} {U T : Sub} :
    permSet π U ⊆ permSet π T ↔ U ⊆ T := by
  constructor
  · exact fun h _ hx => perm_mem.mp (h (perm_mem.mpr hx))
  · intro h j hj
    obtain ⟨i,rfl⟩ := π.surjective j
    exact perm_mem.mpr (h (perm_mem.mp hj))

@[simp] theorem perm_inverse (π : Perm) (U : Sub) :
    permSet π (permSet π.symm U) = U := by
  ext i
  obtain ⟨x,rfl⟩ := π.surjective i
  rw [perm_mem]
  have h := @perm_mem π.symm U (π x)
  simpa only [Equiv.symm_apply_apply] using h

@[simp] theorem perm_skip (π : Perm) (o : Col) :
    permSet π (skip o) = skip (π o) := by
  ext i
  obtain ⟨x,rfl⟩ := π.surjective i
  simp

@[simp] theorem perm_comp (σ π : Perm) (U : Sub) :
    permSet σ (permSet π U) = permSet (π.trans σ) U := by
  ext i
  obtain ⟨x,rfl⟩ := (π.trans σ).surjective i
  rw [perm_mem]
  simp

variable {m q : ℕ} {B S : Rows m} {E : Ends m q}

@[simp] theorem permRows_comp (σ π : Perm) (S : Rows m) :
    permRows σ (permRows π S) = permRows (π.trans σ) S := by
  funext r
  exact perm_comp σ π _

@[simp] theorem perm_size (π : Perm) (S : Rows m) :
    size (permRows π S) = size S := by simp [size, permRows]

@[simp] theorem perm_freq (π : Perm) (S : Rows m) (U : Sub) :
    freq (permRows π S) (permSet π U) = freq S U := by
  have hh : covers (permRows π S) (permSet π U) = covers S U := by
    ext r
    simp [permRows]
  exact congrArg card hh

@[simp] theorem perm_profile (π : Perm) (S : Rows m) (U : Sub) :
    profile (permRows π S) (permSet π U) = profile S U := by simp [profile]

theorem High.permute {o : Col} (h : High S o) (π : Perm) :
    High (permRows π S) (π o) := by
  intro T hT ht
  have hsub : permSet π.symm T ⊆ skip o := by
    rw [← perm_subset (π := π), perm_inverse, perm_skip]
    exact ht
  have hh := h _ ((perm_card π.symm T).trans hT) hsub
  rw [← perm_freq π S, perm_inverse] at hh
  exact hh

theorem permCell_inj (π : Perm) : Function.Injective (@permCell m π) := by
  intro a b he
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  exact Prod.ext hf (π.injective hs)

theorem Valid.permute (h : Valid B S E) (π : Perm) :
    Valid (permRows π B) (permRows π S) (permEnds π E) := by
  constructor
  · intro r s hrs i j hij
    obtain ⟨x,rfl⟩ := π.surjective i
    obtain ⟨y,rfl⟩ := π.surjective j
    simp only [permRows, perm_mem]
    exact h.free r s hrs x y (fun e => hij (congrArg π e))
  · exact (permCell_inj π).comp h.inj
  · intro a
    simpa only [permEnds, permCell, permRows, perm_mem] using h.fresh a
  · intro r i
    obtain ⟨x,rfl⟩ := π.surjective i
    have he (a : Fin q × Bool) : permEnds π E a = (r,π x) ↔ E a = (r,x) :=
      by
        change permCell π (E a) = permCell π (r,x) ↔ _
        exact (permCell_inj π).eq_iff
    simp only [permRows, perm_mem, he]
    exact h.occ r x
  · intro a
    simp only [C2, permEnds, permCell, permRows, perm_mem, ne_eq, Equiv.apply_eq_iff_eq]
    exact h.c2 a
  · intro a t htr hts u
    obtain ⟨x,rfl⟩ := π.surjective u
    simp only [permRows, permEnds, permCell, perm_mem, ne_eq, Equiv.apply_eq_iff_eq]
    exact h.c3 a t htr hts x

end WidthFive
