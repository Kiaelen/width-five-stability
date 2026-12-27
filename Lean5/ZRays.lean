import ZRefined

/-!
# The six homogeneous inequalities and their seven extremal directions

The integral statement is about decomposition after multiplication by two.
The generators are realized up to scale by optimal grids of arbitrarily
large order. Individual lattice points in the cone need not be realizable.
-/

namespace WidthFive
open Finset

set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

/-- With natural coordinates, nonnegativity of J is automatic. -/
def Facets (r j k d : ℕ) : Prop :=
  j ≤ k ∧ k ≤ j+2*r ∧ 2*k ≤ d+r+j ∧ 3*r ≤ d+j ∧ 4*r ≤ d+j+k

/-- Twice the vector is a nonnegative integer sum of the seven primitive rays. -/
def DoubledSpan (r j k d : ℕ) : Prop :=
  ∃ a b c e f g h : ℕ,
    2*r = c+e+f+g+h ∧
    2*j = b+2*c+f ∧
    2*k = b+2*c+2*e+f+g ∧
    2*d = a+b+c+3*e+2*f+3*g+4*h

theorem doubled_span_iff (r j k d : ℕ) : DoubledSpan r j k d ↔ Facets r j k d := by
  unfold DoubledSpan Facets
  constructor
  · rintro ⟨a,b,c,e,f,g,h,hr,hj,hk,hd⟩
    omega
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    by_cases ha : 2*r ≤ k
    · refine ⟨2*(d+r+j-2*k),2*(k-2*r),2*r-(k-j),k-j,0,0,0,?_⟩
      omega
    by_cases hb : r ≤ k
    · by_cases hc : k-j ≤ 2*r-k
      · refine ⟨2*(d+j-3*r),0,2*(k-r),0,2*(2*r-k-(k-j)),2*(k-j),0,?_⟩
        omega
      · refine ⟨2*(d+j-3*r),0,j,k-j-(2*r-k),0,2*(2*r-k),0,?_⟩
        omega
    · refine ⟨2*(d+j+k-4*r),0,0,0,2*j,2*(k-j),2*(r-k),?_⟩
      omega

theorem cone_bound {m q : ℕ} {B S : Rows m} {E : Ends m q}
    (hm : 10 ≤ m) (hb : MaximumBase B) (h : Valid B S E) (hq : m < q+4) :
    ∃ π : Perm, Matches (permRows π S) special ∧
      DoubledSpan (badCount (permRows π S)) (badPairs S E)
        (outside (permRows π S) (permEnds π E)) (9*m-38-8*q) := by
  obtain ⟨π,hp,_,hr,h₁,h₂,h₃,h₄,h₅⟩ := refined_stability hm hb h hq
  refine ⟨π,hp,(doubled_span_iff ..).mpr ?_⟩
  unfold Facets
  omega

def OptimalPoint (m r j k d : ℕ) : Prop :=
  ∃ (q : ℕ) (B S : Rows m) (E : Ends m q),
    10 ≤ m ∧ m < q+4 ∧ q = F m ∧ MaximumBase B ∧ Valid B S E ∧ Matches S special ∧
    badCount S = r ∧ badPairs S E = j ∧ outside S E = k ∧ 8*q+d+38 = 9*m

namespace Build

variable {m n q t r j k d : ℕ}

def RayGrid (m q r j k : ℕ) : Prop :=
  ∃ (B S : Rows m) (E : Ends m q),
    Valid B S E ∧ size B = m+10 ∧ closed S E ∧
    badCount S = r ∧ badPairs S E = j ∧ outside S E = k

theorem RayGrid.optimal (h : RayGrid m q r j k)
    (hm : 24 ≤ m) (hd : 8*q+d+38 = 9*m) (hl : d < 8) : OptimalPoint m r j k d := by
  obtain ⟨B,S,E,hv,hs,hc,hr,hj,hk⟩ := h
  have hb : MaximumBase B := ⟨hv.free,fun D hf => by have := (base_bound hf).1; omega⟩
  obtain ⟨π,hp,_⟩ := joint_stability (by omega) hb hv (by omega)
  refine ⟨q,B,S,E,by omega,by omega,?_,hb,hv,cover_special hc.1.triples hp,hr,hj,hk,hd⟩
  rw [F_formula _ (by omega),if_neg (by omega)]
  omega

theorem append_hits (S : Rows m) (T : Rows n) (E : Ends m q) (G : Ends n t) :
    badPairs (Fin.append S T) (joinEnds E G) = badPairs S E + badPairs T G := by
  have as_sum {a b : ℕ} (U : Rows a) (J : Ends a b) :
      badPairs U J = ∑ i : Fin b, if Corner (U (J (i,false)).1) (J (i,false)).2
              (U (J (i,true)).1) (J (i,true)).2 then (1:ℕ) else 0 := by
    simp only [badPairs,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  simp only [as_sum,Fin.sum_univ_add,joinL,joinR,liftL,liftR,Fin.append_left,Fin.append_right]

theorem append_outside (S : Rows m) (T : Rows n) (E : Ends m q) (G : Ends n t) :
    outside (Fin.append S T) (joinEnds E G) = outside S E + outside T G := by
  have as_sum {a b : ℕ} (U : Rows a) (J : Ends a b) :
      outside U J = ∑ i : Fin b, if ¬Channel (U (J (i,false)).1) (J (i,false)).2
              (U (J (i,true)).1) (J (i,true)).2 then (1:ℕ) else 0 := by
    simp only [outside,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  simp only [as_sum,Fin.sum_univ_add,joinL,joinR,liftL,liftR,Fin.append_left,Fin.append_right]

theorem RayGrid.append (h : RayGrid m q r j k)
    {B' S' : Rows n} {G : Ends n t} (h' : Valid B' S' G) (hb' : size B' = n)
    (hc' : closed S' G) (hs' : sparse B') (hr' : badCount S' = 0)
    (hj' : badPairs S' G = 0) (hk' : outside S' G = 0) : RayGrid (m+n) (q+t) r j k := by
  obtain ⟨B,S,E,hv,hb,hc,hr,hj,hk⟩ := h
  have hc₀ := append_closed hc hc'
  refine ⟨Fin.append B B',Fin.append S S',joinEnds E G,
    ⟨append_free hv.free hs',join_inj hv.inj h'.inj,?_,?_,?_,closed_c3 hc₀⟩,
    by rw [append_size,hb,hb'];omega,hc₀,by rw [append_bad,hr,hr',Nat.add_zero],
    by rw [append_hits,hj,hj',Nat.add_zero],by rw [append_outside,hk,hk',Nat.add_zero]⟩
  · rintro ⟨i,x⟩
    induction i using Fin.addCases with
    | left l => simpa only [joinL,liftL,Fin.append_left] using hv.fresh (l,x)
    | right l => simpa only [joinR,liftR,Fin.append_right] using h'.fresh (l,x)
  · intro i x
    induction i using Fin.addCases with
    | left l => simpa only [Fin.append_left,append_occ] using hv.occ l x
    | right l => simpa only [Fin.append_right,append_occ'] using h'.occ l x
  · intro i
    induction i using Fin.addCases with
    | left l =>
      simp only [joinL,liftL,C2,Fin.append_left]
      intro ne
      exact hv.c2 l (fun he => ne (congrArg (Fin.castAdd n) he))
    | right l =>
      simp only [joinR,liftR,C2,Fin.append_right]
      intro ne
      exact h'.c2 l (fun he => ne (congrArg (Fin.natAdd m) he))

open Saturating

theorem RayGrid.more (h : RayGrid m q r j k) : RayGrid (m+8) (q+9) r j k := by
  have hc : closed step0.s step0.e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free step0.b := free_sparse step0.b (single_sparse step0.f)
  have hv : backCheck step0.b step0.s step0.e step0.back := by
    unfold backCheck C2
    decide +kernel
  exact h.append (back_valid _ _ _ _ hf hc hv) (by decide +kernel) hc (single_sparse step0.f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem RayGrid.tail (h : RayGrid m q r j k)
    (hm : 24 ≤ m) (hd : 8*q+d+38 = 9*m) (hl : d < 8) (a : ℕ) :
    OptimalPoint (m+8*a) r j k d := by
  have ht : RayGrid (m+8*a) (q+9*a) r j k := by
    induction a with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero] using h
    | succ a ih => simpa only [Nat.mul_succ,← Nat.add_assoc] using ih.more
  exact ht.optimal (by omega) (by omega) hl

namespace Rays

namespace Ray1

def f : Fin 14 → Col := fun i =>
  if i.val < 6 then 1 else
  if i.val < 12 then 3 else
  4

def b : Rows 24 := Fin.append bare (single f)

def s : Rows 24 := fun i =>
  if i.val < 6 then {0,1,2,3} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  if i.val < 22 then {2,3,4} else
  if i.val < 23 then {0,1,4} else
  {2,3,4}

def e : Ends 24 22 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (16,4) else (3,0)
  | 1 => if a.2 then (17,4) else (4,0)
  | 2 => if a.2 then (18,4) else (5,0)
  | 3 => if a.2 then (19,4) else (1,1)
  | 4 => if a.2 then (20,4) else (2,1)
  | 5 => if a.2 then (21,4) else (5,1)
  | 6 => if a.2 then (10,4) else (0,2)
  | 7 => if a.2 then (11,4) else (2,2)
  | 8 => if a.2 then (12,4) else (4,2)
  | 9 => if a.2 then (13,4) else (0,3)
  | 10 => if a.2 then (14,4) else (1,3)
  | 11 => if a.2 then (15,4) else (3,3)
  | 12 => if a.2 then (9,2) else (7,0)
  | 13 => if a.2 then (16,2) else (10,0)
  | 14 => if a.2 then (17,2) else (11,0)
  | 15 => if a.2 then (18,2) else (12,0)
  | 16 => if a.2 then (19,2) else (13,0)
  | 17 => if a.2 then (20,2) else (14,0)
  | 18 => if a.2 then (21,2) else (15,0)
  | 19 => if a.2 then (23,2) else (22,0)
  | 20 => if a.2 then (8,3) else (6,1)
  | _ => if a.2 then (23,3) else (22,1)

def back : Cell 24 → Fin 22 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (6,false) else (9,false)
  | 1 => if z.2 = 1 then (3,false) else (10,false)
  | 2 => if z.2 = 1 then (4,false) else (7,false)
  | 3 => if z.2 = 0 then (0,false) else (11,false)
  | 4 => if z.2 = 0 then (1,false) else (8,false)
  | 5 => if z.2 = 0 then (2,false) else (5,false)
  | 6 => (20,false)
  | 7 => (12,false)
  | 8 => (20,true)
  | 9 => (12,true)
  | 10 => if z.2 = 4 then (6,true) else (13,false)
  | 11 => if z.2 = 4 then (7,true) else (14,false)
  | 12 => if z.2 = 4 then (8,true) else (15,false)
  | 13 => if z.2 = 4 then (9,true) else (16,false)
  | 14 => if z.2 = 4 then (10,true) else (17,false)
  | 15 => if z.2 = 4 then (11,true) else (18,false)
  | 16 => if z.2 = 4 then (0,true) else (13,true)
  | 17 => if z.2 = 4 then (1,true) else (14,true)
  | 18 => if z.2 = 4 then (2,true) else (15,true)
  | 19 => if z.2 = 4 then (3,true) else (16,true)
  | 20 => if z.2 = 4 then (4,true) else (17,true)
  | 21 => if z.2 = 4 then (5,true) else (18,true)
  | 22 => if z.2 = 0 then (19,false) else (21,false)
  | _ => if z.2 = 2 then (19,true) else (21,true)

theorem ok : RayGrid 24 22 0 0 0 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Ray1

namespace Ray2

def f : Fin 14 → Col := fun i =>
  if i.val < 6 then 1 else
  if i.val < 12 then 3 else
  if i.val < 13 then 0 else
  2

def b : Rows 24 := Fin.append bare (single f)

def s : Rows 24 := fun i =>
  if i.val < 6 then {0,1,2,3} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  if i.val < 22 then {2,3,4} else
  if i.val < 23 then {0,1,4} else
  {2,3,4}

def e : Ends 24 22 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (23,3) else (22,4)
  | 1 => if a.2 then (22,1) else (23,4)
  | 2 => if a.2 then (16,4) else (3,0)
  | 3 => if a.2 then (17,4) else (4,0)
  | 4 => if a.2 then (18,4) else (5,0)
  | 5 => if a.2 then (19,4) else (1,1)
  | 6 => if a.2 then (20,4) else (2,1)
  | 7 => if a.2 then (21,4) else (5,1)
  | 8 => if a.2 then (10,4) else (0,2)
  | 9 => if a.2 then (11,4) else (2,2)
  | 10 => if a.2 then (12,4) else (4,2)
  | 11 => if a.2 then (13,4) else (0,3)
  | 12 => if a.2 then (14,4) else (1,3)
  | 13 => if a.2 then (15,4) else (3,3)
  | 14 => if a.2 then (9,2) else (7,0)
  | 15 => if a.2 then (16,2) else (10,0)
  | 16 => if a.2 then (17,2) else (11,0)
  | 17 => if a.2 then (18,2) else (12,0)
  | 18 => if a.2 then (19,2) else (13,0)
  | 19 => if a.2 then (20,2) else (14,0)
  | 20 => if a.2 then (21,2) else (15,0)
  | _ => if a.2 then (8,3) else (6,1)

def back : Cell 24 → Fin 22 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (8,false) else (11,false)
  | 1 => if z.2 = 1 then (5,false) else (12,false)
  | 2 => if z.2 = 1 then (6,false) else (9,false)
  | 3 => if z.2 = 0 then (2,false) else (13,false)
  | 4 => if z.2 = 0 then (3,false) else (10,false)
  | 5 => if z.2 = 0 then (4,false) else (7,false)
  | 6 => (21,false)
  | 7 => (14,false)
  | 8 => (21,true)
  | 9 => (14,true)
  | 10 => if z.2 = 4 then (8,true) else (15,false)
  | 11 => if z.2 = 4 then (9,true) else (16,false)
  | 12 => if z.2 = 4 then (10,true) else (17,false)
  | 13 => if z.2 = 4 then (11,true) else (18,false)
  | 14 => if z.2 = 4 then (12,true) else (19,false)
  | 15 => if z.2 = 4 then (13,true) else (20,false)
  | 16 => if z.2 = 4 then (2,true) else (15,true)
  | 17 => if z.2 = 4 then (3,true) else (16,true)
  | 18 => if z.2 = 4 then (4,true) else (17,true)
  | 19 => if z.2 = 4 then (5,true) else (18,true)
  | 20 => if z.2 = 4 then (6,true) else (19,true)
  | 21 => if z.2 = 4 then (7,true) else (20,true)
  | 22 => if z.2 = 4 then (0,false) else (1,true)
  | _ => if z.2 = 3 then (0,true) else (1,false)

theorem ok : RayGrid 24 22 0 2 2 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Ray2

namespace Ray3

def f : Fin 14 → Col := fun i =>
  if i.val < 6 then 1 else
  if i.val < 12 then 3 else
  if i.val < 13 then 0 else
  2

def b : Rows 24 := Fin.append bare (single f)

def s : Rows 24 := fun i =>
  if i.val < 6 then {0,1,2,3} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  if i.val < 22 then {2,3,4} else
  if i.val < 23 then {0,1,2} else
  {0,2,3}

def e : Ends 24 22 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (21,2) else (22,1)
  | 1 => if a.2 then (20,2) else (22,2)
  | 2 => if a.2 then (15,0) else (23,3)
  | 3 => if a.2 then (14,0) else (23,0)
  | 4 => if a.2 then (16,4) else (3,0)
  | 5 => if a.2 then (17,4) else (4,0)
  | 6 => if a.2 then (18,4) else (5,0)
  | 7 => if a.2 then (19,4) else (1,1)
  | 8 => if a.2 then (20,4) else (2,1)
  | 9 => if a.2 then (21,4) else (5,1)
  | 10 => if a.2 then (10,4) else (0,2)
  | 11 => if a.2 then (11,4) else (2,2)
  | 12 => if a.2 then (12,4) else (4,2)
  | 13 => if a.2 then (13,4) else (0,3)
  | 14 => if a.2 then (14,4) else (1,3)
  | 15 => if a.2 then (15,4) else (3,3)
  | 16 => if a.2 then (9,2) else (7,0)
  | 17 => if a.2 then (16,2) else (10,0)
  | 18 => if a.2 then (17,2) else (11,0)
  | 19 => if a.2 then (18,2) else (12,0)
  | 20 => if a.2 then (19,2) else (13,0)
  | _ => if a.2 then (8,3) else (6,1)

def back : Cell 24 → Fin 22 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (10,false) else (13,false)
  | 1 => if z.2 = 1 then (7,false) else (14,false)
  | 2 => if z.2 = 1 then (8,false) else (11,false)
  | 3 => if z.2 = 0 then (4,false) else (15,false)
  | 4 => if z.2 = 0 then (5,false) else (12,false)
  | 5 => if z.2 = 0 then (6,false) else (9,false)
  | 6 => (21,false)
  | 7 => (16,false)
  | 8 => (21,true)
  | 9 => (16,true)
  | 10 => if z.2 = 4 then (10,true) else (17,false)
  | 11 => if z.2 = 4 then (11,true) else (18,false)
  | 12 => if z.2 = 4 then (12,true) else (19,false)
  | 13 => if z.2 = 4 then (13,true) else (20,false)
  | 14 => if z.2 = 0 then (3,true) else (14,true)
  | 15 => if z.2 = 0 then (2,true) else (15,true)
  | 16 => if z.2 = 4 then (4,true) else (17,true)
  | 17 => if z.2 = 4 then (5,true) else (18,true)
  | 18 => if z.2 = 4 then (6,true) else (19,true)
  | 19 => if z.2 = 4 then (7,true) else (20,true)
  | 20 => if z.2 = 2 then (1,true) else (8,true)
  | 21 => if z.2 = 2 then (0,true) else (9,true)
  | 22 => if z.2 = 1 then (0,false) else (1,false)
  | _ => if z.2 = 3 then (2,false) else (3,false)

theorem ok : RayGrid 24 22 2 4 4 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Ray3

namespace Ray4

def f : Fin 15 → Col := fun i =>
  if i.val < 6 then 1 else
  if i.val < 12 then 3 else
  if i.val < 14 then 0 else
  2

def b : Rows 25 := Fin.append bare (single f)

def s : Rows 25 := fun i =>
  if i.val < 6 then {0,1,2,3} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  if i.val < 22 then {2,3,4} else
  if i.val < 23 then {0,1,2} else
  if i.val < 24 then {0,1,4} else
  {2,3,4}

def e : Ends 25 23 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (24,4) else (22,1)
  | 1 => if a.2 then (23,4) else (22,2)
  | 2 => if a.2 then (16,4) else (3,0)
  | 3 => if a.2 then (17,4) else (4,0)
  | 4 => if a.2 then (18,4) else (5,0)
  | 5 => if a.2 then (19,4) else (1,1)
  | 6 => if a.2 then (20,4) else (2,1)
  | 7 => if a.2 then (21,4) else (5,1)
  | 8 => if a.2 then (10,4) else (0,2)
  | 9 => if a.2 then (11,4) else (2,2)
  | 10 => if a.2 then (12,4) else (4,2)
  | 11 => if a.2 then (13,4) else (0,3)
  | 12 => if a.2 then (14,4) else (1,3)
  | 13 => if a.2 then (15,4) else (3,3)
  | 14 => if a.2 then (9,2) else (7,0)
  | 15 => if a.2 then (16,2) else (10,0)
  | 16 => if a.2 then (17,2) else (11,0)
  | 17 => if a.2 then (18,2) else (12,0)
  | 18 => if a.2 then (19,2) else (13,0)
  | 19 => if a.2 then (20,2) else (14,0)
  | 20 => if a.2 then (21,2) else (15,0)
  | 21 => if a.2 then (8,3) else (6,1)
  | _ => if a.2 then (24,3) else (23,1)

def back : Cell 25 → Fin 23 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (8,false) else (11,false)
  | 1 => if z.2 = 1 then (5,false) else (12,false)
  | 2 => if z.2 = 1 then (6,false) else (9,false)
  | 3 => if z.2 = 0 then (2,false) else (13,false)
  | 4 => if z.2 = 0 then (3,false) else (10,false)
  | 5 => if z.2 = 0 then (4,false) else (7,false)
  | 6 => (21,false)
  | 7 => (14,false)
  | 8 => (21,true)
  | 9 => (14,true)
  | 10 => if z.2 = 4 then (8,true) else (15,false)
  | 11 => if z.2 = 4 then (9,true) else (16,false)
  | 12 => if z.2 = 4 then (10,true) else (17,false)
  | 13 => if z.2 = 4 then (11,true) else (18,false)
  | 14 => if z.2 = 4 then (12,true) else (19,false)
  | 15 => if z.2 = 4 then (13,true) else (20,false)
  | 16 => if z.2 = 4 then (2,true) else (15,true)
  | 17 => if z.2 = 4 then (3,true) else (16,true)
  | 18 => if z.2 = 4 then (4,true) else (17,true)
  | 19 => if z.2 = 4 then (5,true) else (18,true)
  | 20 => if z.2 = 4 then (6,true) else (19,true)
  | 21 => if z.2 = 4 then (7,true) else (20,true)
  | 22 => if z.2 = 1 then (0,false) else (1,false)
  | 23 => if z.2 = 4 then (1,true) else (22,false)
  | _ => if z.2 = 4 then (0,true) else (22,true)

theorem ok : RayGrid 25 23 1 0 2 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Ray4

namespace Ray5

def f : Fin 14 → Col := fun i =>
  if i.val < 6 then 1 else
  if i.val < 12 then 3 else
  if i.val < 13 then 2 else
  3

def b : Rows 24 := Fin.append bare (single f)

def s : Rows 24 := fun i =>
  if i.val < 1 then {0,1,2,3} else
  if i.val < 2 then {0,1,2} else
  if i.val < 6 then {0,1,2,3} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  if i.val < 22 then {2,3,4} else
  if i.val < 23 then {0,1,2,3} else
  {2,3,4}

def e : Ends 24 22 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (23,2) else (1,1)
  | 1 => if a.2 then (16,4) else (3,0)
  | 2 => if a.2 then (17,4) else (4,0)
  | 3 => if a.2 then (18,4) else (5,0)
  | 4 => if a.2 then (19,4) else (22,0)
  | 5 => if a.2 then (20,4) else (2,1)
  | 6 => if a.2 then (21,4) else (5,1)
  | 7 => if a.2 then (23,4) else (22,1)
  | 8 => if a.2 then (10,4) else (0,2)
  | 9 => if a.2 then (11,4) else (2,2)
  | 10 => if a.2 then (12,4) else (4,2)
  | 11 => if a.2 then (13,4) else (0,3)
  | 12 => if a.2 then (14,4) else (3,3)
  | 13 => if a.2 then (15,4) else (22,3)
  | 14 => if a.2 then (9,2) else (7,0)
  | 15 => if a.2 then (16,2) else (10,0)
  | 16 => if a.2 then (17,2) else (11,0)
  | 17 => if a.2 then (18,2) else (12,0)
  | 18 => if a.2 then (19,2) else (13,0)
  | 19 => if a.2 then (20,2) else (14,0)
  | 20 => if a.2 then (21,2) else (15,0)
  | _ => if a.2 then (8,3) else (6,1)

def back : Cell 24 → Fin 22 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (8,false) else (11,false)
  | 1 => (0,false)
  | 2 => if z.2 = 1 then (5,false) else (9,false)
  | 3 => if z.2 = 0 then (1,false) else (12,false)
  | 4 => if z.2 = 0 then (2,false) else (10,false)
  | 5 => if z.2 = 0 then (3,false) else (6,false)
  | 6 => (21,false)
  | 7 => (14,false)
  | 8 => (21,true)
  | 9 => (14,true)
  | 10 => if z.2 = 4 then (8,true) else (15,false)
  | 11 => if z.2 = 4 then (9,true) else (16,false)
  | 12 => if z.2 = 4 then (10,true) else (17,false)
  | 13 => if z.2 = 4 then (11,true) else (18,false)
  | 14 => if z.2 = 4 then (12,true) else (19,false)
  | 15 => if z.2 = 4 then (13,true) else (20,false)
  | 16 => if z.2 = 4 then (1,true) else (15,true)
  | 17 => if z.2 = 4 then (2,true) else (16,true)
  | 18 => if z.2 = 4 then (3,true) else (17,true)
  | 19 => if z.2 = 4 then (4,true) else (18,true)
  | 20 => if z.2 = 4 then (5,true) else (19,true)
  | 21 => if z.2 = 4 then (6,true) else (20,true)
  | 22 => if z.2 = 0 then (4,false) else if z.2 = 1 then (7,false) else (13,false)
  | _ => if z.2 = 2 then (0,true) else (7,true)

theorem ok : RayGrid 24 22 1 1 1 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Ray5

namespace Ray6

def f : Fin 15 → Col := fun i =>
  if i.val < 6 then 1 else
  if i.val < 12 then 3 else
  if i.val < 14 then 0 else
  2

def b : Rows 25 := Fin.append bare (single f)

def s : Rows 25 := fun i =>
  if i.val < 1 then {0,1,2,3} else
  if i.val < 2 then {0,1,2} else
  if i.val < 6 then {0,1,2,3} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  if i.val < 22 then {2,3,4} else
  if i.val < 23 then {0,1,2,3} else
  if i.val < 24 then {0,1,4} else
  {2,3,4}

def e : Ends 25 23 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (24,4) else (1,1)
  | 1 => if a.2 then (16,4) else (3,0)
  | 2 => if a.2 then (17,4) else (4,0)
  | 3 => if a.2 then (18,4) else (5,0)
  | 4 => if a.2 then (19,4) else (2,1)
  | 5 => if a.2 then (20,4) else (5,1)
  | 6 => if a.2 then (21,4) else (22,1)
  | 7 => if a.2 then (10,4) else (0,2)
  | 8 => if a.2 then (11,4) else (2,2)
  | 9 => if a.2 then (12,4) else (4,2)
  | 10 => if a.2 then (13,4) else (22,2)
  | 11 => if a.2 then (14,4) else (0,3)
  | 12 => if a.2 then (15,4) else (3,3)
  | 13 => if a.2 then (23,4) else (22,3)
  | 14 => if a.2 then (9,2) else (7,0)
  | 15 => if a.2 then (16,2) else (10,0)
  | 16 => if a.2 then (17,2) else (11,0)
  | 17 => if a.2 then (18,2) else (12,0)
  | 18 => if a.2 then (19,2) else (13,0)
  | 19 => if a.2 then (20,2) else (14,0)
  | 20 => if a.2 then (21,2) else (15,0)
  | 21 => if a.2 then (8,3) else (6,1)
  | _ => if a.2 then (24,3) else (23,1)

def back : Cell 25 → Fin 23 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (7,false) else (11,false)
  | 1 => (0,false)
  | 2 => if z.2 = 1 then (4,false) else (8,false)
  | 3 => if z.2 = 0 then (1,false) else (12,false)
  | 4 => if z.2 = 0 then (2,false) else (9,false)
  | 5 => if z.2 = 0 then (3,false) else (5,false)
  | 6 => (21,false)
  | 7 => (14,false)
  | 8 => (21,true)
  | 9 => (14,true)
  | 10 => if z.2 = 4 then (7,true) else (15,false)
  | 11 => if z.2 = 4 then (8,true) else (16,false)
  | 12 => if z.2 = 4 then (9,true) else (17,false)
  | 13 => if z.2 = 4 then (10,true) else (18,false)
  | 14 => if z.2 = 4 then (11,true) else (19,false)
  | 15 => if z.2 = 4 then (12,true) else (20,false)
  | 16 => if z.2 = 4 then (1,true) else (15,true)
  | 17 => if z.2 = 4 then (2,true) else (16,true)
  | 18 => if z.2 = 4 then (3,true) else (17,true)
  | 19 => if z.2 = 4 then (4,true) else (18,true)
  | 20 => if z.2 = 4 then (5,true) else (19,true)
  | 21 => if z.2 = 4 then (6,true) else (20,true)
  | 22 => if z.2 = 1 then (6,false) else if z.2 = 2 then (10,false) else (13,false)
  | 23 => if z.2 = 4 then (13,true) else (22,false)
  | _ => if z.2 = 4 then (0,true) else (22,true)

theorem ok : RayGrid 25 23 1 0 1 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Ray6

namespace Ray7

def f : Fin 16 → Col := fun i =>
  if i.val < 6 then 1 else
  if i.val < 12 then 3 else
  if i.val < 15 then 0 else
  2

def b : Rows 26 := Fin.append bare (single f)

def s : Rows 26 := fun i =>
  if i.val < 6 then {0,1,2,3} else
  if i.val < 7 then {0,4} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  if i.val < 22 then {2,3,4} else
  if i.val < 23 then {0,1,2,3} else
  if i.val < 25 then {0,1,4} else
  {2,3,4}

def e : Ends 26 24 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (16,4) else (3,0)
  | 1 => if a.2 then (17,4) else (4,0)
  | 2 => if a.2 then (18,4) else (5,0)
  | 3 => if a.2 then (19,4) else (1,1)
  | 4 => if a.2 then (20,4) else (2,1)
  | 5 => if a.2 then (21,4) else (5,1)
  | 6 => if a.2 then (25,4) else (22,1)
  | 7 => if a.2 then (10,4) else (0,2)
  | 8 => if a.2 then (11,4) else (2,2)
  | 9 => if a.2 then (12,4) else (4,2)
  | 10 => if a.2 then (13,4) else (22,2)
  | 11 => if a.2 then (14,4) else (0,3)
  | 12 => if a.2 then (15,4) else (1,3)
  | 13 => if a.2 then (23,4) else (3,3)
  | 14 => if a.2 then (24,4) else (22,3)
  | 15 => if a.2 then (9,2) else (7,0)
  | 16 => if a.2 then (16,2) else (10,0)
  | 17 => if a.2 then (17,2) else (11,0)
  | 18 => if a.2 then (18,2) else (12,0)
  | 19 => if a.2 then (19,2) else (13,0)
  | 20 => if a.2 then (20,2) else (14,0)
  | 21 => if a.2 then (21,2) else (15,0)
  | 22 => if a.2 then (8,3) else (23,1)
  | _ => if a.2 then (25,3) else (24,1)

def back : Cell 26 → Fin 24 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (7,false) else (11,false)
  | 1 => if z.2 = 1 then (3,false) else (12,false)
  | 2 => if z.2 = 1 then (4,false) else (8,false)
  | 3 => if z.2 = 0 then (0,false) else (13,false)
  | 4 => if z.2 = 0 then (1,false) else (9,false)
  | 5 => if z.2 = 0 then (2,false) else (5,false)
  | 6 => (0,false)
  | 7 => (15,false)
  | 8 => (22,true)
  | 9 => (15,true)
  | 10 => if z.2 = 4 then (7,true) else (16,false)
  | 11 => if z.2 = 4 then (8,true) else (17,false)
  | 12 => if z.2 = 4 then (9,true) else (18,false)
  | 13 => if z.2 = 4 then (10,true) else (19,false)
  | 14 => if z.2 = 4 then (11,true) else (20,false)
  | 15 => if z.2 = 4 then (12,true) else (21,false)
  | 16 => if z.2 = 4 then (0,true) else (16,true)
  | 17 => if z.2 = 4 then (1,true) else (17,true)
  | 18 => if z.2 = 4 then (2,true) else (18,true)
  | 19 => if z.2 = 4 then (3,true) else (19,true)
  | 20 => if z.2 = 4 then (4,true) else (20,true)
  | 21 => if z.2 = 4 then (5,true) else (21,true)
  | 22 => if z.2 = 1 then (6,false) else if z.2 = 2 then (10,false) else (14,false)
  | 23 => if z.2 = 4 then (13,true) else (22,false)
  | 24 => if z.2 = 4 then (14,true) else (23,false)
  | _ => if z.2 = 4 then (6,true) else (23,true)

theorem ok : RayGrid 26 24 1 0 0 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Ray7

end Rays
end Build

/-- For every a, all seven directions occur at optimal pair counts.
The first three displayed vectors are twice the primitive generators. -/
theorem optimal_rays (a : ℕ) :
    OptimalPoint (24+8*a) 0 0 0 2 ∧
    OptimalPoint (24+8*a) 0 2 2 2 ∧
    OptimalPoint (24+8*a) 2 4 4 2 ∧
    OptimalPoint (25+8*a) 1 0 2 3 ∧
    OptimalPoint (24+8*a) 1 1 1 2 ∧
    OptimalPoint (25+8*a) 1 0 1 3 ∧
    OptimalPoint (26+8*a) 1 0 0 4 := by
  exact ⟨Build.Rays.Ray1.ok.tail (by decide) (by decide) (by decide) a,
    Build.Rays.Ray2.ok.tail (by decide) (by decide) (by decide) a,
    Build.Rays.Ray3.ok.tail (by decide) (by decide) (by decide) a,
    Build.Rays.Ray4.ok.tail (by decide) (by decide) (by decide) a,
    Build.Rays.Ray5.ok.tail (by decide) (by decide) (by decide) a,
    Build.Rays.Ray6.ok.tail (by decide) (by decide) (by decide) a,
    Build.Rays.Ray7.ok.tail (by decide) (by decide) (by decide) a⟩

end WidthFive

#print axioms WidthFive.doubled_span_iff
#print axioms WidthFive.cone_bound
#print axioms WidthFive.optimal_rays
