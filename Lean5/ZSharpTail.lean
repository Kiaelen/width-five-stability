import ZSharpBase

namespace WidthFive

set_option maxHeartbeats 1800000

theorem criteria {k q r : ℕ}
    (ht : 8*q + r = 52 + 9*k)
    (h₁ : 12 + r ≤ k) (h₂ : 11*r ≤ 3*k+28)
    (he : 12 + r = k → 2 ∣ r) :
    Feasible k q r := by
  refine ⟨(k-12-r)/8,by omega,by omega,by omega,?_⟩
  intro h
  exact he (by omega)

theorem before_start {t m : ℕ} (hm : m+1 = start t) :
    24 ≤ m ∧ ¬ Feasible (m-10) (F m - t) (rowLimit m t) := by
  have hl := (forced_at (m := m) (t := t) (by omega)).1
  refine ⟨hl,?_⟩
  unfold rowLimit
  rw [F_formula _ (by omega),if_neg (by omega)]
  unfold start at hm
  rintro ⟨s,hk,hq,hr,he⟩
  by_cases ht : t = 0
  · have := he (by omega)
    omega
  · omega

theorem at_optimum (m : ℕ) (hm : 30 ≤ m) :
    ∃ (B S : Rows m) (E : Ends m (F m)), MaximumBase B ∧ Valid B S E ∧
    Matches S special ∧ badCount S = (9*m-38)%8 ∧ badPairs S E = 2*((9*m-38)%8) := by
  simpa only [rowLimit,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using
    fixed_deficit_attainment (t := 0) (m := m) hm

end WidthFive
