import ZDefectBase

/-! Five starting grids and four extension modules saturating the row bound.
The map back is used only to check occupancy and injectivity. -/
namespace WidthFive.Build.Saturating
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def bare : Rows 10 := fun i =>
  match i.val with
  | 0 => {0,1}
  | 1 => {0,2}
  | 2 => {0,3}
  | 3 => {1,2}
  | 4 => {1,3}
  | 5 => {2,3}
  | 6 => {0,4}
  | 7 => {1,4}
  | 8 => {2,4}
  | _ => {3,4}

lemma bare_free : Free bare := by
  unfold Free
  decide +kernel

def single {n : ℕ} (f : Fin n → Col) : Rows n := fun i => {f i}

lemma single_sparse {n : ℕ} (f : Fin n → Col) : sparse (single f) := by
  intro i x y hx hy
  simp only [single,mem_singleton] at hx hy
  exact hx.trans hy.symm

namespace seed0

def f : Fin 12 → Col := fun i =>
  if i.val < 6 then 1 else
  3

def b : Rows 22 := Fin.append bare (single f)

def s : Rows 22 := fun i =>
  if i.val < 6 then {0,1,2,3} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  {2,3,4}

def e : Ends 22 20 := fun a =>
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
  | _ => if a.2 then (8,3) else (6,1)

def back : Cell 22 → Fin 20 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (6,false) else (9,false)
  | 1 => if z.2 = 1 then (3,false) else (10,false)
  | 2 => if z.2 = 1 then (4,false) else (7,false)
  | 3 => if z.2 = 0 then (0,false) else (11,false)
  | 4 => if z.2 = 0 then (1,false) else (8,false)
  | 5 => if z.2 = 0 then (2,false) else (5,false)
  | 6 => (19,false)
  | 7 => (12,false)
  | 8 => (19,true)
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
  | _ => if z.2 = 4 then (5,true) else (18,true)

theorem ok : counted 22 20 32 0 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,by decide +kernel⟩

end seed0

namespace seed2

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

theorem ok : counted 24 22 34 2 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,by decide +kernel⟩

end seed2

namespace seed4

def f : Fin 16 → Col := fun i =>
  if i.val < 6 then 1 else
  if i.val < 12 then 3 else
  if i.val < 14 then 0 else
  2

def b : Rows 26 := Fin.append bare (single f)

def s : Rows 26 := fun i =>
  if i.val < 6 then {0,1,2,3} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  if i.val < 22 then {2,3,4} else
  if i.val < 24 then {0,1,2} else
  {0,2,3}

def e : Ends 26 24 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (21,2) else (22,1)
  | 1 => if a.2 then (20,2) else (23,1)
  | 2 => if a.2 then (19,2) else (22,2)
  | 3 => if a.2 then (18,2) else (23,2)
  | 4 => if a.2 then (15,0) else (24,3)
  | 5 => if a.2 then (14,0) else (25,3)
  | 6 => if a.2 then (13,0) else (24,0)
  | 7 => if a.2 then (12,0) else (25,0)
  | 8 => if a.2 then (16,4) else (3,0)
  | 9 => if a.2 then (17,4) else (4,0)
  | 10 => if a.2 then (18,4) else (5,0)
  | 11 => if a.2 then (19,4) else (1,1)
  | 12 => if a.2 then (20,4) else (2,1)
  | 13 => if a.2 then (21,4) else (5,1)
  | 14 => if a.2 then (10,4) else (0,2)
  | 15 => if a.2 then (11,4) else (2,2)
  | 16 => if a.2 then (12,4) else (4,2)
  | 17 => if a.2 then (13,4) else (0,3)
  | 18 => if a.2 then (14,4) else (1,3)
  | 19 => if a.2 then (15,4) else (3,3)
  | 20 => if a.2 then (9,2) else (7,0)
  | 21 => if a.2 then (16,2) else (10,0)
  | 22 => if a.2 then (17,2) else (11,0)
  | _ => if a.2 then (8,3) else (6,1)

def back : Cell 26 → Fin 24 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (14,false) else (17,false)
  | 1 => if z.2 = 1 then (11,false) else (18,false)
  | 2 => if z.2 = 1 then (12,false) else (15,false)
  | 3 => if z.2 = 0 then (8,false) else (19,false)
  | 4 => if z.2 = 0 then (9,false) else (16,false)
  | 5 => if z.2 = 0 then (10,false) else (13,false)
  | 6 => (23,false)
  | 7 => (20,false)
  | 8 => (23,true)
  | 9 => (20,true)
  | 10 => if z.2 = 4 then (14,true) else (21,false)
  | 11 => if z.2 = 4 then (15,true) else (22,false)
  | 12 => if z.2 = 0 then (7,true) else (16,true)
  | 13 => if z.2 = 0 then (6,true) else (17,true)
  | 14 => if z.2 = 0 then (5,true) else (18,true)
  | 15 => if z.2 = 0 then (4,true) else (19,true)
  | 16 => if z.2 = 4 then (8,true) else (21,true)
  | 17 => if z.2 = 4 then (9,true) else (22,true)
  | 18 => if z.2 = 2 then (3,true) else (10,true)
  | 19 => if z.2 = 2 then (2,true) else (11,true)
  | 20 => if z.2 = 2 then (1,true) else (12,true)
  | 21 => if z.2 = 2 then (0,true) else (13,true)
  | 22 => if z.2 = 1 then (0,false) else (2,false)
  | 23 => if z.2 = 1 then (1,false) else (3,false)
  | 24 => if z.2 = 3 then (4,false) else (6,false)
  | _ => if z.2 = 3 then (5,false) else (7,false)

theorem ok : counted 26 24 36 4 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,by decide +kernel⟩

end seed4

namespace seed6

def f : Fin 18 → Col := fun i =>
  if i.val < 6 then 1 else
  if i.val < 12 then 3 else
  if i.val < 15 then 0 else
  2

def b : Rows 28 := Fin.append bare (single f)

def s : Rows 28 := fun i =>
  if i.val < 6 then {0,1,2,3} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  if i.val < 22 then {2,3,4} else
  if i.val < 25 then {0,1,2} else
  {0,2,3}

def e : Ends 28 26 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (21,2) else (22,1)
  | 1 => if a.2 then (20,2) else (23,1)
  | 2 => if a.2 then (19,2) else (24,1)
  | 3 => if a.2 then (18,2) else (22,2)
  | 4 => if a.2 then (17,2) else (23,2)
  | 5 => if a.2 then (16,2) else (24,2)
  | 6 => if a.2 then (15,0) else (25,3)
  | 7 => if a.2 then (14,0) else (26,3)
  | 8 => if a.2 then (13,0) else (27,3)
  | 9 => if a.2 then (12,0) else (25,0)
  | 10 => if a.2 then (11,0) else (26,0)
  | 11 => if a.2 then (10,0) else (27,0)
  | 12 => if a.2 then (16,4) else (3,0)
  | 13 => if a.2 then (17,4) else (4,0)
  | 14 => if a.2 then (18,4) else (5,0)
  | 15 => if a.2 then (19,4) else (1,1)
  | 16 => if a.2 then (20,4) else (2,1)
  | 17 => if a.2 then (21,4) else (5,1)
  | 18 => if a.2 then (10,4) else (0,2)
  | 19 => if a.2 then (11,4) else (2,2)
  | 20 => if a.2 then (12,4) else (4,2)
  | 21 => if a.2 then (13,4) else (0,3)
  | 22 => if a.2 then (14,4) else (1,3)
  | 23 => if a.2 then (15,4) else (3,3)
  | 24 => if a.2 then (9,2) else (7,0)
  | _ => if a.2 then (8,3) else (6,1)

def back : Cell 28 → Fin 26 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (18,false) else (21,false)
  | 1 => if z.2 = 1 then (15,false) else (22,false)
  | 2 => if z.2 = 1 then (16,false) else (19,false)
  | 3 => if z.2 = 0 then (12,false) else (23,false)
  | 4 => if z.2 = 0 then (13,false) else (20,false)
  | 5 => if z.2 = 0 then (14,false) else (17,false)
  | 6 => (25,false)
  | 7 => (24,false)
  | 8 => (25,true)
  | 9 => (24,true)
  | 10 => if z.2 = 0 then (11,true) else (18,true)
  | 11 => if z.2 = 0 then (10,true) else (19,true)
  | 12 => if z.2 = 0 then (9,true) else (20,true)
  | 13 => if z.2 = 0 then (8,true) else (21,true)
  | 14 => if z.2 = 0 then (7,true) else (22,true)
  | 15 => if z.2 = 0 then (6,true) else (23,true)
  | 16 => if z.2 = 2 then (5,true) else (12,true)
  | 17 => if z.2 = 2 then (4,true) else (13,true)
  | 18 => if z.2 = 2 then (3,true) else (14,true)
  | 19 => if z.2 = 2 then (2,true) else (15,true)
  | 20 => if z.2 = 2 then (1,true) else (16,true)
  | 21 => if z.2 = 2 then (0,true) else (17,true)
  | 22 => if z.2 = 1 then (0,false) else (3,false)
  | 23 => if z.2 = 1 then (1,false) else (4,false)
  | 24 => if z.2 = 1 then (2,false) else (5,false)
  | 25 => if z.2 = 3 then (6,false) else (9,false)
  | 26 => if z.2 = 3 then (7,false) else (10,false)
  | _ => if z.2 = 3 then (8,false) else (11,false)

theorem ok : counted 28 26 38 6 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,by decide +kernel⟩

end seed6

namespace seed8

def f : Fin 20 → Col := fun i =>
  if i.val < 6 then 1 else
  if i.val < 12 then 3 else
  if i.val < 16 then 0 else
  2

def b : Rows 30 := Fin.append bare (single f)

def s : Rows 30 := fun i =>
  if i.val < 6 then {0,1,2,3} else
  if i.val < 8 then {0,1,4} else
  if i.val < 10 then {2,3,4} else
  if i.val < 16 then {0,1,4} else
  if i.val < 22 then {2,3,4} else
  if i.val < 26 then {0,1,2} else
  {0,2,3}

def e : Ends 30 28 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (21,2) else (22,1)
  | 1 => if a.2 then (20,2) else (23,1)
  | 2 => if a.2 then (19,2) else (24,1)
  | 3 => if a.2 then (18,2) else (25,1)
  | 4 => if a.2 then (17,2) else (22,2)
  | 5 => if a.2 then (16,2) else (23,2)
  | 6 => if a.2 then (9,2) else (24,2)
  | 7 => if a.2 then (8,3) else (25,2)
  | 8 => if a.2 then (15,0) else (26,3)
  | 9 => if a.2 then (14,0) else (27,3)
  | 10 => if a.2 then (13,0) else (28,3)
  | 11 => if a.2 then (12,0) else (29,3)
  | 12 => if a.2 then (11,0) else (26,0)
  | 13 => if a.2 then (10,0) else (27,0)
  | 14 => if a.2 then (7,0) else (28,0)
  | 15 => if a.2 then (6,1) else (29,0)
  | 16 => if a.2 then (16,4) else (3,0)
  | 17 => if a.2 then (17,4) else (4,0)
  | 18 => if a.2 then (18,4) else (5,0)
  | 19 => if a.2 then (19,4) else (1,1)
  | 20 => if a.2 then (20,4) else (2,1)
  | 21 => if a.2 then (21,4) else (5,1)
  | 22 => if a.2 then (10,4) else (0,2)
  | 23 => if a.2 then (11,4) else (2,2)
  | 24 => if a.2 then (12,4) else (4,2)
  | 25 => if a.2 then (13,4) else (0,3)
  | 26 => if a.2 then (14,4) else (1,3)
  | _ => if a.2 then (15,4) else (3,3)

def back : Cell 30 → Fin 28 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 2 then (22,false) else (25,false)
  | 1 => if z.2 = 1 then (19,false) else (26,false)
  | 2 => if z.2 = 1 then (20,false) else (23,false)
  | 3 => if z.2 = 0 then (16,false) else (27,false)
  | 4 => if z.2 = 0 then (17,false) else (24,false)
  | 5 => if z.2 = 0 then (18,false) else (21,false)
  | 6 => (15,true)
  | 7 => (14,true)
  | 8 => (7,true)
  | 9 => (6,true)
  | 10 => if z.2 = 0 then (13,true) else (22,true)
  | 11 => if z.2 = 0 then (12,true) else (23,true)
  | 12 => if z.2 = 0 then (11,true) else (24,true)
  | 13 => if z.2 = 0 then (10,true) else (25,true)
  | 14 => if z.2 = 0 then (9,true) else (26,true)
  | 15 => if z.2 = 0 then (8,true) else (27,true)
  | 16 => if z.2 = 2 then (5,true) else (16,true)
  | 17 => if z.2 = 2 then (4,true) else (17,true)
  | 18 => if z.2 = 2 then (3,true) else (18,true)
  | 19 => if z.2 = 2 then (2,true) else (19,true)
  | 20 => if z.2 = 2 then (1,true) else (20,true)
  | 21 => if z.2 = 2 then (0,true) else (21,true)
  | 22 => if z.2 = 1 then (0,false) else (4,false)
  | 23 => if z.2 = 1 then (1,false) else (5,false)
  | 24 => if z.2 = 1 then (2,false) else (6,false)
  | 25 => if z.2 = 1 then (3,false) else (7,false)
  | 26 => if z.2 = 3 then (8,false) else (12,false)
  | 27 => if z.2 = 3 then (9,false) else (13,false)
  | 28 => if z.2 = 3 then (10,false) else (14,false)
  | _ => if z.2 = 3 then (11,false) else (15,false)

theorem ok : counted 30 28 40 8 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := append_free bare_free (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,by decide +kernel⟩

end seed8

namespace step0

def f : Fin 8 → Col := fun i =>
  if i.val < 1 then 0 else
  if i.val < 2 then 2 else
  if i.val < 5 then 1 else
  3

def b : Rows 8 := single f

def s : Rows 8 := fun i =>
  if i.val < 2 then {0,1,2,3} else
  if i.val < 5 then {0,1,4} else
  {2,3,4}

def e : Ends 8 9 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (5,4) else (1,0)
  | 1 => if a.2 then (6,4) else (0,1)
  | 2 => if a.2 then (7,4) else (1,1)
  | 3 => if a.2 then (2,4) else (0,2)
  | 4 => if a.2 then (3,4) else (0,3)
  | 5 => if a.2 then (4,4) else (1,3)
  | 6 => if a.2 then (5,2) else (2,0)
  | 7 => if a.2 then (6,2) else (3,0)
  | _ => if a.2 then (7,2) else (4,0)

def back : Cell 8 → Fin 9 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 1 then (1,false) else if z.2 = 2 then (3,false) else (4,false)
  | 1 => if z.2 = 0 then (0,false) else if z.2 = 1 then (2,false) else (5,false)
  | 2 => if z.2 = 4 then (3,true) else (6,false)
  | 3 => if z.2 = 4 then (4,true) else (7,false)
  | 4 => if z.2 = 4 then (5,true) else (8,false)
  | 5 => if z.2 = 4 then (0,true) else (6,true)
  | 6 => if z.2 = 4 then (1,true) else (7,true)
  | _ => if z.2 = 4 then (2,true) else (8,true)

theorem ok : extraRows 8 9 0 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := free_sparse b (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,by decide +kernel,single_sparse f⟩

end step0

namespace step1

def f : Fin 9 → Col := fun i =>
  if i.val < 2 then 0 else
  if i.val < 6 then 1 else
  if i.val < 8 then 3 else
  2

def b : Rows 9 := single f

def s : Rows 9 := fun i =>
  if i.val < 2 then {0,1,2,3} else
  if i.val < 6 then {0,1,4} else
  if i.val < 8 then {2,3,4} else
  {0,2,3}

def e : Ends 9 10 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (5,0) else (8,3)
  | 1 => if a.2 then (4,0) else (8,0)
  | 2 => if a.2 then (6,4) else (0,1)
  | 3 => if a.2 then (7,4) else (1,1)
  | 4 => if a.2 then (2,4) else (0,2)
  | 5 => if a.2 then (3,4) else (1,2)
  | 6 => if a.2 then (4,4) else (0,3)
  | 7 => if a.2 then (5,4) else (1,3)
  | 8 => if a.2 then (6,2) else (2,0)
  | _ => if a.2 then (7,2) else (3,0)

def back : Cell 9 → Fin 10 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 1 then (2,false) else if z.2 = 2 then (4,false) else (6,false)
  | 1 => if z.2 = 1 then (3,false) else if z.2 = 2 then (5,false) else (7,false)
  | 2 => if z.2 = 4 then (4,true) else (8,false)
  | 3 => if z.2 = 4 then (5,true) else (9,false)
  | 4 => if z.2 = 0 then (1,true) else (6,true)
  | 5 => if z.2 = 0 then (0,true) else (7,true)
  | 6 => if z.2 = 4 then (2,true) else (8,true)
  | 7 => if z.2 = 4 then (3,true) else (9,true)
  | _ => if z.2 = 3 then (0,false) else (1,false)

theorem ok : extraRows 9 10 1 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := free_sparse b (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,by decide +kernel,single_sparse f⟩

end step1

namespace step2

def f : Fin 10 → Col := fun i =>
  if i.val < 1 then 0 else
  if i.val < 2 then 2 else
  if i.val < 5 then 1 else
  if i.val < 8 then 3 else
  if i.val < 9 then 0 else
  2

def b : Rows 10 := single f

def s : Rows 10 := fun i =>
  if i.val < 2 then {0,1,2,3} else
  if i.val < 5 then {0,1,4} else
  if i.val < 8 then {2,3,4} else
  if i.val < 9 then {0,1,2} else
  {0,2,3}

def e : Ends 10 11 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (7,2) else (8,1)
  | 1 => if a.2 then (6,2) else (8,2)
  | 2 => if a.2 then (4,0) else (9,3)
  | 3 => if a.2 then (3,0) else (9,0)
  | 4 => if a.2 then (5,4) else (1,0)
  | 5 => if a.2 then (6,4) else (0,1)
  | 6 => if a.2 then (7,4) else (1,1)
  | 7 => if a.2 then (2,4) else (0,2)
  | 8 => if a.2 then (3,4) else (0,3)
  | 9 => if a.2 then (4,4) else (1,3)
  | _ => if a.2 then (5,2) else (2,0)

def back : Cell 10 → Fin 11 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 1 then (5,false) else if z.2 = 2 then (7,false) else (8,false)
  | 1 => if z.2 = 0 then (4,false) else if z.2 = 1 then (6,false) else (9,false)
  | 2 => if z.2 = 4 then (7,true) else (10,false)
  | 3 => if z.2 = 0 then (3,true) else (8,true)
  | 4 => if z.2 = 0 then (2,true) else (9,true)
  | 5 => if z.2 = 4 then (4,true) else (10,true)
  | 6 => if z.2 = 2 then (1,true) else (5,true)
  | 7 => if z.2 = 2 then (0,true) else (6,true)
  | 8 => if z.2 = 1 then (0,false) else (1,false)
  | _ => if z.2 = 3 then (2,false) else (3,false)

theorem ok : extraRows 10 11 2 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := free_sparse b (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,by decide +kernel,single_sparse f⟩

end step2

namespace step3

def f : Fin 11 → Col := fun i =>
  if i.val < 2 then 0 else
  if i.val < 6 then 1 else
  if i.val < 8 then 3 else
  if i.val < 9 then 0 else
  2

def b : Rows 11 := single f

def s : Rows 11 := fun i =>
  if i.val < 2 then {0,1,2,3} else
  if i.val < 6 then {0,1,4} else
  if i.val < 8 then {2,3,4} else
  if i.val < 9 then {0,1,2} else
  {0,2,3}

def e : Ends 11 12 := fun a =>
  match a.1.val with
  | 0 => if a.2 then (7,2) else (8,1)
  | 1 => if a.2 then (6,2) else (8,2)
  | 2 => if a.2 then (5,0) else (9,3)
  | 3 => if a.2 then (4,0) else (10,3)
  | 4 => if a.2 then (3,0) else (9,0)
  | 5 => if a.2 then (2,0) else (10,0)
  | 6 => if a.2 then (6,4) else (0,1)
  | 7 => if a.2 then (7,4) else (1,1)
  | 8 => if a.2 then (2,4) else (0,2)
  | 9 => if a.2 then (3,4) else (1,2)
  | 10 => if a.2 then (4,4) else (0,3)
  | _ => if a.2 then (5,4) else (1,3)

def back : Cell 11 → Fin 12 × Bool := fun z =>
  match z.1.val with
  | 0 => if z.2 = 1 then (6,false) else if z.2 = 2 then (8,false) else (10,false)
  | 1 => if z.2 = 1 then (7,false) else if z.2 = 2 then (9,false) else (11,false)
  | 2 => if z.2 = 0 then (5,true) else (8,true)
  | 3 => if z.2 = 0 then (4,true) else (9,true)
  | 4 => if z.2 = 0 then (3,true) else (10,true)
  | 5 => if z.2 = 0 then (2,true) else (11,true)
  | 6 => if z.2 = 2 then (1,true) else (6,true)
  | 7 => if z.2 = 2 then (0,true) else (7,true)
  | 8 => if z.2 = 1 then (0,false) else (1,false)
  | 9 => if z.2 = 3 then (2,false) else (4,false)
  | _ => if z.2 = 3 then (3,false) else (5,false)

theorem ok : extraRows 11 12 3 := by
  have hc : closed s e := by
    unfold closed covered safe
    decide +kernel
  have hf : Free b := free_sparse b (single_sparse f)
  have h : backCheck b s e back := by
    unfold backCheck C2
    decide +kernel
  exact ⟨b,s,e,back_valid b s e back hf hc h,by decide +kernel,hc,by decide +kernel,single_sparse f⟩

end step3

end WidthFive.Build.Saturating
