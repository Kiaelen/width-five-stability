import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Lattice

/-!
# The limited augmented Zarankiewicz number in five columns

The definitions below use ordinary cells indexed by a row and a column.
Each edge has two endpoints, indexed by Booleans. Injectivity makes the
edges disjoint and rules out repeated endpoints within any edge.
-/

namespace WidthFive
open Finset

abbrev Col := Fin 5
abbrev Cell (m : ℕ) := Fin m × Col
abbrev Rows (m : ℕ) := Fin m → Finset Col
abbrev Ends (m q : ℕ) := Fin q × Bool → Cell m

def size {m : ℕ} (B : Rows m) : ℕ := ∑ r, (B r).card

def Free {m : ℕ} (B : Rows m) : Prop :=
  ∀ r s : Fin m, r ≠ s → ∀ i j : Col, i ≠ j →
    i ∈ B r → j ∈ B r → i ∈ B s → j ∈ B s → False

def MaximumBase {m : ℕ} (B : Rows m) : Prop :=
  Free B ∧ ∀ D : Rows m, Free D → size D ≤ size B

def C2 {m : ℕ} (S : Rows m) (p q : Cell m) : Prop :=
  p.1 ≠ q.1 → p.2 ≠ q.2 → q.2 ∈ S p.1 → p.2 ∈ S q.1 → False

def C3 {m : ℕ} (S : Rows m) (p q : Cell m) : Prop :=
  ∀ t : Fin m, t ≠ p.1 → t ≠ q.1 → ∀ u : Col, u ≠ p.2 → u ≠ q.2 →
    u ∈ S t → p.2 ∈ S t → q.2 ∈ S t → u ∈ S p.1 → u ∈ S q.1 → False

structure Valid {m q : ℕ} (B S : Rows m) (E : Ends m q) : Prop where
  free : Free B
  inj : Function.Injective E
  fresh : ∀ a, (E a).2 ∉ B (E a).1
  occ : ∀ r i, i ∈ S r ↔ i ∈ B r ∨ ∃ a, E a = (r, i)
  c2 : ∀ a, C2 S (E (a, false)) (E (a, true))
  c3 : ∀ a, C3 S (E (a, false)) (E (a, true))

def attainable (m n : ℕ) : Prop :=
  ∃ (q : ℕ) (B S : Rows m) (E : Ends m q),
    MaximumBase B ∧ Valid B S E ∧ n = size B + q

noncomputable def zL (m : ℕ) : ℕ := sSup {n | attainable m n}

def extra (k : ℕ) : ℕ :=
  (52 + 9*k) / 8 - (if k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 13 then 1 else 0)

def Lower (k : ℕ) : Prop :=
  ∃ (B S : Rows (k+10)) (E : Ends (k+10) (extra k)), Valid B S E ∧ size B = k+20

end WidthFive
