import ZDual
namespace WidthFive
open Finset

def allSets : Finset Sub := (univ : Sub).powerset

@[simp] theorem mem_allSets (R : Sub) : R ∈ allSets := by simp [allSets]

def rowBound (p c z : Sub → ℕ) (w : Sub → Col → ℕ) (d : ℕ) : Prop :=
  ∀ S ∈ allSets, Admitted p S →
    ∀ b ∈ S.powerset, b.card = 1 ∨ b.card = 2 →
      (∑ i ∈ S \ b, w S i) ≤
        (if b.card = 1 then d else c b) + ∑ U ∈ S.powersetCard 3, z U

def pairBound (p : Sub → ℕ) (w : Sub → Col → ℕ) (e : ℕ) : Prop :=
  ∀ S ∈ allSets, 2 ≤ S.card → Admitted p S → ∀ i ∈ S,
    ∀ T ∈ allSets, 2 ≤ T.card → Admitted p T → ∀ j ∈ T,
      e ≤ w S i + w T j ∨ ¬Allowed p S i T j

def budgetOk (p c z : Sub → ℕ) (cap : ℕ) : Prop :=
  ((∑ b ∈ subsets 2, c b) + (∑ U ∈ subsets 3, z U) ≤ cap) ∧
  ∀ U ∈ subsets 3, z U = 0 ∨ p U = 1

instance (p c z : Sub → ℕ) (w : Sub → Col → ℕ) (d : ℕ) :
    Decidable (rowBound p c z w d) := by unfold rowBound; infer_instance

instance (p : Sub → ℕ) (w : Sub → Col → ℕ) (e : ℕ) :
    Decidable (pairBound p w e) := by unfold pairBound; infer_instance

instance (p c z : Sub → ℕ) (cap : ℕ) :
    Decidable (budgetOk p c z cap) := by unfold budgetOk; infer_instance

def Cert (P K Z W : ℕ) : Prop :=
  budgetOk (dig P) (dig K) (dig Z) 27 ∧
  rowBound (dig P) (dig K) (dig Z) (weight W) 4 ∧
  pairBound (dig P) (weight W) 4

instance (P K Z W : ℕ) : Decidable (Cert P K Z W) := by unfold Cert; infer_instance

end WidthFive
