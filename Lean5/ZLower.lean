import ZLowerTables

/-! The number of added edges grows by nine every eight rows
from the initial range 14 ≤ k ≤ 21 onwards. -/

namespace WidthFive
open Build

private theorem initial {k : ℕ} (hk : 6 ≤ k) (h7 : k ≠ 7) (hlt : k < 22) :
    block (k+10) (extra k) (k+20) := by
  have : k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨
      k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := by
    omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact six.ok
  · exact add six.ok two.ok
  · exact add six.ok three.ok
  · exact add (add six.ok two.ok) two.ok
  · exact add (add six.ok two.ok) three.ok
  · exact twelve.ok
  · exact add (add (add six.ok two.ok) two.ok) three.ok
  · exact add twelve.ok two.ok
  · exact add twelve.ok three.ok
  · exact add (add twelve.ok two.ok) two.ok
  · exact add (add twelve.ok two.ok) three.ok
  · exact add (add twelve.ok three.ok) three.ok
  · exact add (add (add twelve.ok two.ok) two.ok) three.ok
  · exact add twelve.ok eight.ok
  · exact add twelve.ok nine.ok

private theorem large (k : ℕ) (hk : 6 ≤ k) (h7 : k ≠ 7) :
    block (k+10) (extra k) (k+20) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hlt : k < 22
    · exact initial hk h7 hlt
    have h := add (ih (k-8) (by omega) (by omega) (by omega)) eight.ok
    have he : extra (k-8) + 9 = extra k := by
      unfold extra
      rw [if_neg (by omega),if_neg (by omega)]
      omega
    rwa [show k-8+10+8=k+10 by omega, he, show k-8+20+8=k+20 by omega] at h

theorem lower (k : ℕ) : Lower k := by
  by_cases hs : 6 ≤ k ∧ k ≠ 7
  · obtain ⟨B,S,E,v,h,_⟩ := large k hs.1 hs.2
    exact ⟨B,S,E,v,h⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact k0.ok
  · exact k1.ok
  · exact k2.ok
  · exact k3.ok
  · exact k4.ok
  · exact k5.ok
  · exact k7.ok

end WidthFive
