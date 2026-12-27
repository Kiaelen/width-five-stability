import ZBlock

/-!
Two integral perturbations of the eight-unit bound. The first one
detects the minimal number of singleton bases. The second charges
eleven extra units per defect. The mod-four labels record the
remaining obstruction when the first perturbation is tight.
-/
namespace WidthFive
open Finset

set_option maxHeartbeats 4200000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 500
set_option synthInstance.maxHeartbeats 500000

namespace Necessary

def fee (j : Bool) (b : Sub) : ℕ :=
  if center ∈ b then (if j then 132 else 128) else (if j then 194 else 190)

def price (j : Bool) (T : Sub) (i : Col) : ℕ :=
  if T.card ≤ 2 then (if center ∈ T then 164 else 132)
  else if T.card = 4 then (if j then 97 else 95)
  else if center ∈ T then
    if i = center then (if j then 159 else 161) else (if j then 132 else 128)
  else (if j then 124 else 128)

def singleton (j : Bool) : ℕ := if j then 291 else 289

def debit (j : Bool) : ℕ := if j then 43 else 33

def rowCost (j : Bool) (T b : Sub) : ℕ :=
  (∑ i ∈ T \ b, price j T i) + (if ¬Whole T then debit j else 0)

def budget (j : Bool) (b : Sub) : ℕ :=
  if b.card = 1 then singleton j else fee j b

theorem rows : ∀ j : Bool, ∀ T ∈ allSets, Admitted special T →
    ∀ b ∈ T.powerset, b.card = 1 ∨ b.card = 2 →
      rowCost j T b ≤ budget j b := by decide +kernel

theorem edges : ∀ j : Bool, pairBound special (price j) 256 := by decide +kernel

theorem pair_total : ∀ j : Bool, (∑ b ∈ subsets 2, fee j b) =
    if j then 1692 else 1652 := by decide +kernel

def label (T : Sub) (i : Col) : ℕ :=
  if T.card = 4 then (if i ∈ A then 1 else 3)
  else if center ∈ T then
    if 0 ∈ T then (if i = center then 1 else 3)
    else (if i = center then 3 else 1)
  else if 0 ∈ T ∧ 1 ∈ T then 3 else 1

def pairCode (b : Sub) : ℕ :=
  if center ∈ b then (if 0 ∈ b ∨ 1 ∈ b then 3 else 1)
  else (∑ i ∈ ({0,1,2,3} : Sub) \ b, if i ∈ A then 1 else 3)

theorem label_rows : ∀ T ∈ allSets, Admitted special T →
    ∀ b ∈ T.powerset, b.card = 1 ∨ b.card = 2 →
      rowCost false T b = budget false b →
      (∑ i ∈ T \ b, label T i) % 4 =
      ((if b.card = 1 then 4 else pairCode b) + (if ¬Whole T then 2 else 0)) % 4 := by
  decide +kernel

theorem label_edges : ∀ T ∈ allSets, 2 ≤ T.card → Admitted special T → ∀ i ∈ T,
    ∀ U ∈ allSets, 2 ≤ U.card → Admitted special U → ∀ j ∈ U,
    price false T i + price false U j = 256 → Allowed special T i U j →
      label T i + label U j = 4 := by decide +kernel

theorem pairCode_total : (∑ b ∈ subsets 2, pairCode b) = 32 := by decide +kernel

end Necessary
end WidthFive
