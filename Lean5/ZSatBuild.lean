import ZSatTables

/-!
# Constructions attaining the irregular-row bound

The initial grids cover the five even values up to eight. A step contributes
eight plus d rows and nine plus d pairs for any d from zero to three.
-/

namespace WidthFive
open Build Build.Saturating

private theorem extra_rows (d : ℕ) (hd : d ≤ 3) :
    extraRows (8+d) (9+d) d := by
  interval_cases d
  · exact step0.ok
  · exact step1.ok
  · exact step2.ok
  · exact step3.ok

theorem counted_eq (s r : ℕ) (hr : r ≤ 8+3*s) (he : s = 0 → 2 ∣ r) :
    counted (22+8*s+r) (20+9*s+r) (32+8*s+r) r := by
  induction s generalizing r with
  | zero =>
    have H : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 := by
      have := he rfl
      omega
    rcases H with rfl|rfl|rfl|rfl|rfl
    · exact seed0.ok
    · exact seed2.ok
    · exact seed4.ok
    · exact seed6.ok
    · exact seed8.ok
  | succ s ih =>
    obtain ⟨b,d,hb,hd,hbd,heven⟩ :
        ∃ b d : ℕ, b ≤ 8+3*s ∧ d ≤ 3 ∧ b+d = r ∧ (s = 0 → 2 ∣ b) := by
      by_cases hl : r ≤ 8+3*s
      · exact ⟨r-r%2,r%2,by omega,by omega,by omega,by omega⟩
      · exact ⟨8+3*s,r-(8+3*s),by omega,by omega,by omega,by omega⟩
    have c := (ih b hb heven).add (extra_rows d hd)
    rwa [show 22+8*s+b+(8+d) = 22+8*(s+1)+r by omega,
         show 20+9*s+b+(9+d) = 20+9*(s+1)+r by omega,
         show 32+8*s+b+(8+d) = 32+8*(s+1)+r by omega, hbd] at c

theorem saturationWitness {k q r : ℕ} (s : ℕ)
    (hk : k = 12+8*s+r) (hq : q = 20+9*s+r)
    (hr : r ≤ 8+3*s) (he : s = 0 → 2 ∣ r) :
    ∃ (B S : Rows (k+10)) (E : Ends (k+10) q),
      Valid B S E ∧ size B = k+20 ∧ Build.covered S ∧ badCount S = r := by
  have c := counted_eq s r hr he
  rw [show 22+8*s+r=k+10 by omega,← hq,show 32+8*s+r=k+20 by omega] at c
  obtain ⟨B,S,E,h,hb,hc,hd⟩ := c
  exact ⟨B,S,E,h,hb,hc.1,hd⟩

end WidthFive
