import ZExceptionalSum

/-! With a total deficit of one, an edge with positive deficit forces
every row to have deficit zero. This excludes the two kinds of short
rows, and forces the signed discrepancy of that edge to be 1 or 5. -/

namespace WidthFive
open Finset Exc

private theorem exclude {k q : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}
    (h : Valid B S E) (hb : Frame B) (hp : Matches S special) (b : Bool)
    (hd : (k : ℤ) * (scale b + 1 : ℕ) + (8 * scale b - 12 : ℕ) - (q : ℤ) * scale b = 1)
    (hx : 3 * (k : ℤ) - 36 = (if b then 3 else -15)) : False := by
  let D := fun r => rowD b (B r) (S r)
  let X := fun r => rowX (B r) (S r)
  let F := edge (edgeD b) S E
  let Y := edge edgeX S E
  have hD : (∑ r, D r) + (∑ a, F a) = 1 := (totalD b h hb).trans hd
  have hX : (∑ r, X r) + (∑ a, Y a) = (if b then 3 else -15) := (totalX h hb).trans hx
  have hr (r) := Exc.rows (S r) (hp.admitted r) (B r) (h.sub r) (hb.shape r) b
  have ha (a : Fin q) := Exc.pairs _ (hp.admitted _) _ (h.endpoint (a,false))
    _ (hp.admitted _) _ (h.endpoint (a,true)) (hp.allowed h hb a) b
  have nr (r) : 0 ≤ D r := (hr r).1
  have na (a) : 0 ≤ F a := (ha a).1
  have sr : 0 ≤ ∑ r, D r := sum_nonneg fun r _ => nr r
  have sa : 0 ≤ ∑ a, F a := sum_nonneg fun a _ => na a
  have ur (r) : D r ≤ 1 := (point_le D nr r).trans (by omega)
  have ua (a) : F a ≤ 1 := (point_le F na a).trans (by omega)
  have tall (r) : 3 ≤ (S r).card := ((hr r).2.1 (ur r)).1
  have gr (r) : good b (D r) (X r) := ((hr r).2.1 (ur r)).2
  have ga (a) : good b (F a) (Y a) := by
    have t := na a
    have u := ua a
    by_cases he : F a = 0
    · have hy : Y a = 0 := (ha a).2.1 (tall _) (tall _) he
      rw [he, hy]
      exact good_zero b
    have he1 : F a = 1 := by omega
    have le := point_le F na a
    have full (r) : core (S r) := by
      have lb := nr r
      have ub := point_le D nr r
      exact (hr r).2.2 (show D r = 0 by omega)
    rw [he1]
    exact (ha a).2.2 (tall _) (tall _) (full _) (full _) he1
  have g := combine sr sa (le_of_eq hD)
    (sum_good b D X univ nr (by omega) gr) (sum_good b F Y univ na (by omega) ga)
  rw [hD] at g
  exact no_total g hX

theorem exceptional {k q : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}
    (h : Valid B S E) (hb : Frame B) (hp : Matches S special)
    (hk : k = 7 ∨ k = 13) : q ≠ k + 7 + (if k = 13 then 1 else 0) := by
  intro he
  subst q
  rcases hk with rfl | rfl
  · exact exclude h hb hp false (by decide) (by decide)
  · exact exclude h hb hp true (by decide) (by decide)

#print axioms exceptional

end WidthFive
