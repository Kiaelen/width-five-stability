import ZExceptionalLocal

namespace WidthFive.Exc
open Finset

lemma good_zero (b : Bool) : good b 0 0 := by cases b <;> decide +kernel

lemma combine {b : Bool} {d e x y : ℤ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hle : d+e ≤ 1)
    (hx : good b d x) (hy : good b e y) : good b (d+e) (x+y) := by
  cases b <;> simp only [good, Bool.false_eq_true, if_false, if_true] at hx hy ⊢ <;>
    split_ifs at * <;> omega

variable {ι : Type*}

lemma cast_nat_sum (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, (f i : ℤ)) = ↑(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi, ih, Nat.cast_add]

lemma sum_good (b : Bool) (d x : ι → ℤ) (s : Finset ι)
    (hd : ∀ i, 0 ≤ d i) (hs : ∑ i ∈ s, d i ≤ 1)
    (hx : ∀ i, good b (d i) (x i)) :
    good b (∑ i ∈ s, d i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_zero b
  | @insert i s hi ih =>
    rw [sum_insert hi] at hs
    rw [sum_insert hi, sum_insert hi]
    have h := hd i
    exact combine h (sum_nonneg (fun i _ => hd i)) hs (hx i) (ih (by omega))

lemma no_total {b : Bool} {x : ℤ} (hx : good b 1 x) :
    x ≠ (if b then 3 else -15) := by
  intro e
  subst x
  cases b <;> revert hx <;> decide +kernel

lemma point_le (d : ι → ℤ) [Fintype ι] (hd : ∀ i, 0 ≤ d i) (i : ι) :
    d i ≤ ∑ j, d j :=
  single_le_sum (f := d) (fun j _ => hd j) (mem_univ i)

variable {k q : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}

def edge {m n : ℕ} (f : Sub → Col → Sub → Col → ℤ)
    (S : Rows m) (E : Ends m n) (a : Fin n) : ℤ :=
  f (S (E (a,false)).1) (E (a,false)).2 (S (E (a,true)).1) (E (a,true)).2

theorem totalD (b : Bool) (h : Valid B S E) (hb : Frame B) :
    (∑ r, rowD b (B r) (S r)) + (∑ a, edge (edgeD b) S E a) =
      (k : ℤ) * (scale b + 1 : ℕ) + (8 * scale b - 12 : ℕ) - (q : ℤ) * scale b := by
  have hp := hb.prices (pairCost b) (scale b + 1)
  rw [costs] at hp
  have hw := h.sum_edges (fun z => cost b (S z.1) z.2)
  simp only at hw
  simp only [rowD,edge,edgeD,sum_sub_distrib,cast_nat_sum,hw,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp' := congrArg (fun n : ℕ => (n : ℤ)) hp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp' ⊢
  linarith

theorem totalX (h : Valid B S E) (hb : Frame B) :
    (∑ r, rowX (B r) (S r)) + (∑ a, edge edgeX S E a) = 3 * (k : ℤ) - 36 := by
  have hp := hb.prices pairBal 0
  rw [balances] at hp
  have hw := h.sum_edges (fun z => bal (S z.1) z.2)
  have h4 := h.sum_edges (fun _ => 4)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h4
  simp only at hw
  simp only [rowX,edge,edgeX,sum_sub_distrib,sum_add_distrib,cast_nat_sum,hw,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,h4]
  simp only [Nat.mul_zero,add_zero,zero_add] at hp
  simp only [hp,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith

end WidthFive.Exc
