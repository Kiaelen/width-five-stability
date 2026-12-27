import ZLowerBase

/-! Finite starting arrays and rows that can be appended.
All cell, endpoint, and forbidden-pattern checks reduce in the kernel. -/

namespace WidthFive.Build
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace k0
def B : Rows 10 := fun i =>
  match i.val with
    | 0 => {0,3}
    | 1 => {1,2}
    | 2 => {2,3}
    | 3 => {0,2}
    | 4 => {0,4}
    | 5 => {2,4}
    | 6 => {3,4}
    | 7 => {1,3}
    | 8 => {0,1}
    | _ => {1,4}
def S : Rows 10 := fun i =>
  match i.val with
    | 0 => {0,2,3}
    | 1 => {1,2,3}
    | 2 => {1,2,3}
    | 3 => {0,2,4}
    | 4 => {0,2,4}
    | 5 => {0,2,4}
    | 6 => {0,3,4}
    | 7 => {1,3,4}
    | 8 => {0,1,3,4}
    | _ => {1,2,3,4}
def E : Ends 10 6 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (8,3) else (0,2)
    | 1 => if i.2 then (6,0) else (1,3)
    | 2 => if i.2 then (4,2) else (2,1)
    | 3 => if i.2 then (9,3) else (3,4)
    | 4 => if i.2 then (7,4) else (5,0)
    | _ => if i.2 then (9,2) else (8,4)

theorem ok : Lower 0 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel

end k0

namespace k1
def B : Rows 11 := fun i =>
  match i.val with
    | 0 => {3}
    | 1 => {1,2}
    | 2 => {1,3}
    | 3 => {0,1}
    | 4 => {0,4}
    | 5 => {1,4}
    | 6 => {0,2}
    | 7 => {0,3}
    | 8 => {3,4}
    | 9 => {2,3}
    | _ => {2,4}
def S : Rows 11 := fun i =>
  match i.val with
    | 0 => {1,2,3}
    | 1 => {1,2,3}
    | 2 => {1,2,3}
    | 3 => {0,1,4}
    | 4 => {0,1,4}
    | 5 => {0,1,4}
    | 6 => {0,2,4}
    | 7 => {0,3,4}
    | 8 => {2,3,4}
    | 9 => {0,2,3,4}
    | _ => {1,2,3,4}
def E : Ends 11 7 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (5,0) else (0,1)
    | 1 => if i.2 then (9,0) else (0,2)
    | 2 => if i.2 then (7,4) else (1,3)
    | 3 => if i.2 then (6,4) else (2,2)
    | 4 => if i.2 then (8,2) else (3,4)
    | 5 => if i.2 then (10,3) else (4,1)
    | _ => if i.2 then (10,1) else (9,4)

theorem ok : Lower 1 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel

end k1

namespace k2
def B : Rows 12 := fun i =>
  match i.val with
    | 0 => {0,3}
    | 1 => {1,2}
    | 2 => {2,3}
    | 3 => {0,2}
    | 4 => {0,4}
    | 5 => {2,4}
    | 6 => {3,4}
    | 7 => {1,3}
    | 8 => {0,1}
    | 9 => {1,4}
    | 10 => {1}
    | _ => {0}
def S : Rows 12 := fun i =>
  match i.val with
    | 0 => {0,2,3}
    | 1 => {1,2,3}
    | 2 => {1,2,3}
    | 3 => {0,2,4}
    | 4 => {0,2,4}
    | 5 => {0,2,4}
    | 6 => {0,3,4}
    | 7 => {1,3,4}
    | 8 => {0,1,3,4}
    | 9 => {1,2,3,4}
    | 10 => {1,2,3}
    | _ => {0,2,4}
def E : Ends 12 8 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (8,3) else (0,2)
    | 1 => if i.2 then (6,0) else (1,3)
    | 2 => if i.2 then (4,2) else (2,1)
    | 3 => if i.2 then (9,3) else (3,4)
    | 4 => if i.2 then (7,4) else (5,0)
    | 5 => if i.2 then (9,2) else (8,4)
    | 6 => if i.2 then (11,4) else (10,2)
    | _ => if i.2 then (11,2) else (10,3)

theorem ok : Lower 2 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel

end k2

namespace k3
def B : Rows 13 := fun i =>
  match i.val with
    | 0 => {3}
    | 1 => {1,2}
    | 2 => {1,3}
    | 3 => {0,1}
    | 4 => {0,4}
    | 5 => {1,4}
    | 6 => {0,2}
    | 7 => {0,3}
    | 8 => {3,4}
    | 9 => {2,3}
    | 10 => {2,4}
    | 11 => {1}
    | _ => {0}
def S : Rows 13 := fun i =>
  match i.val with
    | 0 => {1,2,3}
    | 1 => {1,2,3}
    | 2 => {1,2,3}
    | 3 => {0,1,4}
    | 4 => {0,1,4}
    | 5 => {0,1,4}
    | 6 => {0,2,4}
    | 7 => {0,3,4}
    | 8 => {2,3,4}
    | 9 => {0,2,3,4}
    | 10 => {1,2,3,4}
    | 11 => {1,2,3}
    | _ => {0,2,4}
def E : Ends 13 9 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (5,0) else (0,1)
    | 1 => if i.2 then (9,0) else (0,2)
    | 2 => if i.2 then (7,4) else (1,3)
    | 3 => if i.2 then (6,4) else (2,2)
    | 4 => if i.2 then (8,2) else (3,4)
    | 5 => if i.2 then (10,3) else (4,1)
    | 6 => if i.2 then (10,1) else (9,4)
    | 7 => if i.2 then (12,4) else (11,2)
    | _ => if i.2 then (12,2) else (11,3)

theorem ok : Lower 3 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel

end k3

namespace k4
def B : Rows 14 := fun i =>
  match i.val with
    | 0 => {0,3}
    | 1 => {1,2}
    | 2 => {2,3}
    | 3 => {0,2}
    | 4 => {0,4}
    | 5 => {2,4}
    | 6 => {3,4}
    | 7 => {1,3}
    | 8 => {0,1}
    | 9 => {1,4}
    | 10 => {1}
    | 11 => {0}
    | 12 => {1}
    | _ => {0}
def S : Rows 14 := fun i =>
  match i.val with
    | 0 => {0,2,3}
    | 1 => {1,2,3}
    | 2 => {1,2,3}
    | 3 => {0,2,4}
    | 4 => {0,2,4}
    | 5 => {0,2,4}
    | 6 => {0,3,4}
    | 7 => {1,3,4}
    | 8 => {0,1,3,4}
    | 9 => {1,2,3,4}
    | 10 => {1,2,3}
    | 11 => {0,2,4}
    | 12 => {1,2,3}
    | _ => {0,2,4}
def E : Ends 14 10 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (8,3) else (0,2)
    | 1 => if i.2 then (6,0) else (1,3)
    | 2 => if i.2 then (4,2) else (2,1)
    | 3 => if i.2 then (9,3) else (3,4)
    | 4 => if i.2 then (7,4) else (5,0)
    | 5 => if i.2 then (9,2) else (8,4)
    | 6 => if i.2 then (11,4) else (10,2)
    | 7 => if i.2 then (11,2) else (10,3)
    | 8 => if i.2 then (13,4) else (12,2)
    | _ => if i.2 then (13,2) else (12,3)

theorem ok : Lower 4 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel

end k4

namespace k5
def B : Rows 15 := fun i =>
  match i.val with
    | 0 => {3}
    | 1 => {1,2}
    | 2 => {1,3}
    | 3 => {0,1}
    | 4 => {0,4}
    | 5 => {1,4}
    | 6 => {0,2}
    | 7 => {0,3}
    | 8 => {3,4}
    | 9 => {2,3}
    | 10 => {2,4}
    | 11 => {1}
    | 12 => {0}
    | 13 => {1}
    | _ => {0}
def S : Rows 15 := fun i =>
  match i.val with
    | 0 => {1,2,3}
    | 1 => {1,2,3}
    | 2 => {1,2,3}
    | 3 => {0,1,4}
    | 4 => {0,1,4}
    | 5 => {0,1,4}
    | 6 => {0,2,4}
    | 7 => {0,3,4}
    | 8 => {2,3,4}
    | 9 => {0,2,3,4}
    | 10 => {1,2,3,4}
    | 11 => {1,2,3}
    | 12 => {0,2,4}
    | 13 => {1,2,3}
    | _ => {0,2,4}
def E : Ends 15 11 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (5,0) else (0,1)
    | 1 => if i.2 then (9,0) else (0,2)
    | 2 => if i.2 then (7,4) else (1,3)
    | 3 => if i.2 then (6,4) else (2,2)
    | 4 => if i.2 then (8,2) else (3,4)
    | 5 => if i.2 then (10,3) else (4,1)
    | 6 => if i.2 then (10,1) else (9,4)
    | 7 => if i.2 then (12,4) else (11,2)
    | 8 => if i.2 then (12,2) else (11,3)
    | 9 => if i.2 then (14,4) else (13,2)
    | _ => if i.2 then (14,2) else (13,3)

theorem ok : Lower 5 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel

end k5

namespace k7
def B : Rows 17 := fun i =>
  match i.val with
    | 0 => {3}
    | 1 => {1,2}
    | 2 => {1,3}
    | 3 => {0,1}
    | 4 => {0,4}
    | 5 => {1,4}
    | 6 => {0,2}
    | 7 => {0,3}
    | 8 => {3,4}
    | 9 => {2,3}
    | 10 => {2,4}
    | 11 => {1}
    | 12 => {0}
    | 13 => {1}
    | 14 => {0}
    | 15 => {1}
    | _ => {0}
def S : Rows 17 := fun i =>
  match i.val with
    | 0 => {1,2,3}
    | 1 => {1,2,3}
    | 2 => {1,2,3}
    | 3 => {0,1,4}
    | 4 => {0,1,4}
    | 5 => {0,1,4}
    | 6 => {0,2,4}
    | 7 => {0,3,4}
    | 8 => {2,3,4}
    | 9 => {0,2,3,4}
    | 10 => {1,2,3,4}
    | 11 => {1,2,3}
    | 12 => {0,2,4}
    | 13 => {1,2,3}
    | 14 => {0,2,4}
    | 15 => {1,2,3}
    | _ => {0,2,4}
def E : Ends 17 13 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (5,0) else (0,1)
    | 1 => if i.2 then (9,0) else (0,2)
    | 2 => if i.2 then (7,4) else (1,3)
    | 3 => if i.2 then (6,4) else (2,2)
    | 4 => if i.2 then (8,2) else (3,4)
    | 5 => if i.2 then (10,3) else (4,1)
    | 6 => if i.2 then (10,1) else (9,4)
    | 7 => if i.2 then (12,4) else (11,2)
    | 8 => if i.2 then (12,2) else (11,3)
    | 9 => if i.2 then (14,4) else (13,2)
    | 10 => if i.2 then (14,2) else (13,3)
    | 11 => if i.2 then (16,4) else (15,2)
    | _ => if i.2 then (16,2) else (15,3)

theorem ok : Lower 7 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel

end k7

namespace six
def B : Rows 16 := fun i =>
  match i.val with
    | 0 => {0,1}
    | 1 => {0,2}
    | 2 => {0,3}
    | 3 => {0,4}
    | 4 => {1,2}
    | 5 => {1,3}
    | 6 => {1,4}
    | 7 => {2,3}
    | 8 => {2,4}
    | 9 => {3,4}
    | 10 => {0}
    | 11 => {0}
    | 12 => {0}
    | 13 => {2}
    | 14 => {2}
    | _ => {2}
def S : Rows 16 := fun i =>
  match i.val with
    | 0 => {0,1,4}
    | 1 => {0,1,2,3}
    | 2 => {0,1,2,3}
    | 3 => {0,1,4}
    | 4 => {0,1,2,3}
    | 5 => {0,1,2,3}
    | 6 => {0,1,4}
    | 7 => {2,3,4}
    | 8 => {2,3,4}
    | 9 => {2,3,4}
    | 10 => {0,1,4}
    | 11 => {0,1,4}
    | 12 => {0,1,4}
    | 13 => {2,3,4}
    | 14 => {2,3,4}
    | _ => {2,3,4}
def E : Ends 16 13 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (7,4) else (1,1)
    | 1 => if i.2 then (13,4) else (2,1)
    | 2 => if i.2 then (14,4) else (4,0)
    | 3 => if i.2 then (15,4) else (5,0)
    | 4 => if i.2 then (0,4) else (1,3)
    | 5 => if i.2 then (10,4) else (2,2)
    | 6 => if i.2 then (11,4) else (4,3)
    | 7 => if i.2 then (12,4) else (5,2)
    | 8 => if i.2 then (8,3) else (3,1)
    | 9 => if i.2 then (9,2) else (6,0)
    | 10 => if i.2 then (13,3) else (10,1)
    | 11 => if i.2 then (14,3) else (11,1)
    | _ => if i.2 then (15,3) else (12,1)

theorem ok : block 16 13 26 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel
  · unfold closed covered safe
    decide +kernel

end six

namespace twelve
def B : Rows 22 := fun i =>
  match i.val with
    | 0 => {0,1}
    | 1 => {0,2}
    | 2 => {0,3}
    | 3 => {0,4}
    | 4 => {1,2}
    | 5 => {1,3}
    | 6 => {1,4}
    | 7 => {2,3}
    | 8 => {2,4}
    | 9 => {3,4}
    | 10 => {0}
    | 11 => {0}
    | 12 => {0}
    | 13 => {0}
    | 14 => {0}
    | 15 => {0}
    | 16 => {2}
    | 17 => {2}
    | 18 => {2}
    | 19 => {2}
    | 20 => {2}
    | _ => {2}
def S : Rows 22 := fun i =>
  match i.val with
    | 0 => {0,1,2,3}
    | 1 => {0,1,2,3}
    | 2 => {0,1,2,3}
    | 3 => {0,1,4}
    | 4 => {0,1,2,3}
    | 5 => {0,1,2,3}
    | 6 => {0,1,4}
    | 7 => {0,1,2,3}
    | 8 => {2,3,4}
    | 9 => {2,3,4}
    | 10 => {0,1,4}
    | 11 => {0,1,4}
    | 12 => {0,1,4}
    | 13 => {0,1,4}
    | 14 => {0,1,4}
    | 15 => {0,1,4}
    | 16 => {2,3,4}
    | 17 => {2,3,4}
    | 18 => {2,3,4}
    | 19 => {2,3,4}
    | 20 => {2,3,4}
    | _ => {2,3,4}
def E : Ends 22 20 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (16,4) else (1,1)
    | 1 => if i.2 then (17,4) else (2,1)
    | 2 => if i.2 then (18,4) else (4,0)
    | 3 => if i.2 then (19,4) else (5,0)
    | 4 => if i.2 then (20,4) else (7,0)
    | 5 => if i.2 then (21,4) else (7,1)
    | 6 => if i.2 then (10,4) else (0,2)
    | 7 => if i.2 then (11,4) else (0,3)
    | 8 => if i.2 then (12,4) else (1,3)
    | 9 => if i.2 then (13,4) else (2,2)
    | 10 => if i.2 then (14,4) else (4,3)
    | 11 => if i.2 then (15,4) else (5,2)
    | 12 => if i.2 then (8,3) else (3,1)
    | 13 => if i.2 then (9,2) else (6,0)
    | 14 => if i.2 then (16,3) else (10,1)
    | 15 => if i.2 then (17,3) else (11,1)
    | 16 => if i.2 then (18,3) else (12,1)
    | 17 => if i.2 then (19,3) else (13,1)
    | 18 => if i.2 then (20,3) else (14,1)
    | _ => if i.2 then (21,3) else (15,1)

theorem ok : block 22 20 32 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel
  · unfold closed covered safe
    decide +kernel

end twelve

namespace two
def B : Rows 2 := fun i =>
  match i.val with
    | 0 => {4}
    | _ => {4}
def S : Rows 2 := fun i =>
  match i.val with
    | 0 => {0,1,4}
    | _ => {2,3,4}
def E : Ends 2 2 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (1,2) else (0,0)
    | _ => if i.2 then (1,3) else (0,1)

theorem ok : extension 2 2 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel
  · unfold closed covered safe
    decide +kernel
  · unfold sparse
    decide +kernel

end two

namespace three
def B : Rows 3 := fun i =>
  match i.val with
    | 0 => {0}
    | 1 => {0}
    | _ => {2}
def S : Rows 3 := fun i =>
  match i.val with
    | 0 => {0,1,2}
    | 1 => {0,1,4}
    | _ => {2,3,4}
def E : Ends 3 3 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (2,4) else (0,1)
    | 1 => if i.2 then (1,4) else (0,2)
    | _ => if i.2 then (2,3) else (1,1)

theorem ok : extension 3 3 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel
  · unfold closed covered safe
    decide +kernel
  · unfold sparse
    decide +kernel

end three

namespace eight
def B : Rows 8 := fun i =>
  match i.val with
    | 0 => {0}
    | 1 => {2}
    | 2 => {0}
    | 3 => {0}
    | 4 => {0}
    | 5 => {2}
    | 6 => {2}
    | _ => {2}
def S : Rows 8 := fun i =>
  match i.val with
    | 0 => {0,1,2,3}
    | 1 => {0,1,2,3}
    | 2 => {0,1,4}
    | 3 => {0,1,4}
    | 4 => {0,1,4}
    | 5 => {2,3,4}
    | 6 => {2,3,4}
    | _ => {2,3,4}
def E : Ends 8 9 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (5,4) else (0,1)
    | 1 => if i.2 then (6,4) else (1,0)
    | 2 => if i.2 then (7,4) else (1,1)
    | 3 => if i.2 then (2,4) else (0,2)
    | 4 => if i.2 then (3,4) else (0,3)
    | 5 => if i.2 then (4,4) else (1,3)
    | 6 => if i.2 then (5,3) else (2,1)
    | 7 => if i.2 then (6,3) else (3,1)
    | _ => if i.2 then (7,3) else (4,1)

theorem ok : extension 8 9 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel
  · unfold closed covered safe
    decide +kernel
  · unfold sparse
    decide +kernel

end eight

namespace nine
def B : Rows 9 := fun i =>
  match i.val with
    | 0 => {0}
    | 1 => {0}
    | 2 => {0}
    | 3 => {0}
    | 4 => {0}
    | 5 => {0}
    | 6 => {2}
    | 7 => {2}
    | _ => {4}
def S : Rows 9 := fun i =>
  match i.val with
    | 0 => {0,1,2,3}
    | 1 => {0,1,2,3}
    | 2 => {0,1,4}
    | 3 => {0,1,4}
    | 4 => {0,1,4}
    | 5 => {0,1,4}
    | 6 => {2,3,4}
    | 7 => {2,3,4}
    | _ => {2,3,4}
def E : Ends 9 10 := fun i =>
  match i.1.val with
    | 0 => if i.2 then (6,4) else (0,1)
    | 1 => if i.2 then (7,4) else (1,1)
    | 2 => if i.2 then (2,4) else (0,2)
    | 3 => if i.2 then (3,4) else (0,3)
    | 4 => if i.2 then (4,4) else (1,2)
    | 5 => if i.2 then (5,4) else (1,3)
    | 6 => if i.2 then (6,3) else (2,1)
    | 7 => if i.2 then (7,3) else (3,1)
    | 8 => if i.2 then (8,2) else (4,1)
    | _ => if i.2 then (8,3) else (5,1)

theorem ok : extension 9 10 := by
  refine ⟨B,S,E,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · unfold Free
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold C2
    decide +kernel
  · unfold C3
    decide +kernel
  · decide +kernel
  · unfold closed covered safe
    decide +kernel
  · unfold sparse
    decide +kernel

end nine

end WidthFive.Build
