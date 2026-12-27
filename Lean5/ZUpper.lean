import ZNormalize
import ZNoHigh
import ZBlock
import ZExceptional

namespace WidthFive
open Finset
variable {k q : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}

theorem Valid.permutedFrame (h : Valid B S E) (hz : size B = k+20) (π : Perm) :
    Frame (permRows π B) :=
  (base_bound (h.permute π).free).2 (by rw [perm_size, hz])

theorem forced (h : Valid B S E) (hz : size B = k+20) (hq : k+6 < q) :
    ∃ π : Perm, Matches (permRows π S) special := by
  have hb := (base_bound h.free).2 (show size B = k+10+10 by omega)
  have hh : ∃ o : Col, High S o := by
    by_contra! hn
    exact Nat.not_lt.mpr (no_high_bound h hb hz hn) hq
  obtain ⟨o,ho⟩ := hh
  obtain ⟨π,hp|⟨g,hg,hm⟩⟩ := normalize ho
  · exact ⟨π,hp⟩
  · obtain ⟨c,z,w,hc⟩ := codeCertified hg
    exact False.elim (Nat.not_lt.mpr (hc.out (h.permute π) (h.permutedFrame hz π) hm) hq)

theorem six_le_extra (k : ℕ) : k+6 ≤ extra k := by
  unfold extra
  split <;> omega

theorem upper (h : Valid B S E) (hz : size B = k+20) : q ≤ extra k := by
  by_cases hq : q ≤ k+6
  · exact hq.trans (six_le_extra k)
  obtain ⟨π,hp⟩ := forced h hz (by omega)
  have h' := h.permute π
  have hb := h.permutedFrame hz π
  have h₄ := Block.bound4 h' hb hp
  have h₈ := Block.bound8 h' hb hp
  have hx := exceptional h' hb hp
  unfold extra
  by_cases hsmall : k = 7 ∨ k = 13
  · have he := hx hsmall
    split_ifs at * <;> omega
  · split <;> omega

theorem structural (h : Valid B S E) (hz : size B = k+20) (hq : k+6 < q) :
    ∃ π : Perm, Matches (permRows π S) special ∧
      8*q + badCount (permRows π S) ≤ 52+9*k ∧
      (8*q = 52+9*k → BlockRule (permRows π S) (permEnds π E)) := by
  obtain ⟨π,hp⟩ := forced h hz hq
  have h' := h.permute π
  have hb := h.permutedFrame hz π
  exact ⟨π,hp,Block.stability h' hb hp,Block.rule h' hb hp⟩

theorem optimal_structure (h : Valid B S E) (hz : size B = k+20)
    (hq : q = extra k) (hk : 14 ≤ k) :
    ∃ π : Perm, Matches (permRows π S) special ∧
      badCount (permRows π S) ≤ 7 ∧
      ((k+10) % 8 = 6 → (∀ r, Whole (permRows π S r)) ∧
        BlockRule (permRows π S) (permEnds π E)) := by
  unfold extra at hq
  rw [if_neg (by omega)] at hq
  obtain ⟨π,hp,hn,hr⟩ := structural h hz (by omega)
  refine ⟨π,hp,by omega,fun hm => ?_⟩
  exact ⟨Block.all_whole (by omega),hr (by omega)⟩

end WidthFive
