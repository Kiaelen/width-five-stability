import ZAggregate
namespace WidthFive
open Finset

set_option maxHeartbeats 3800000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 500
set_option synthInstance.maxHeartbeats 500000

def A : Sub := {0,1}
def Bside : Sub := {2,3}
def center : Col := 4

def Whole (T : Sub) : Prop :=
  T = {0,1,2,3} ∨ T = {0,1,4} ∨ T = {2,3,4}

instance (T : Sub) : Decidable (Whole T) := by unfold Whole; infer_instance

def badCount {m : ℕ} (S : Rows m) : ℕ :=
  (univ.filter (fun r => ¬Whole (S r))).card

def BlockRule {m q : ℕ} (S : Rows m) (E : Ends m q) : Prop :=
  ∀ a : Fin q, (E (a,true)).2 ∉ S (E (a,false)).1 ∧
    (E (a,false)).2 ∉ S (E (a,true)).1

namespace Block

variable {k q : ℕ} {B S : Rows (k+10)} {E : Ends (k+10) q}

def fee4 : Sub → ℕ := dig 158458752915197527304861396992
def w4 : Sub → Col → ℕ := weight 893478226218959073034647144546276487847775897803717241571417652253709720201764400389247163877164577868609989205648712370164976816625953211629622359830998968622823976945959027366251226502004736

theorem budget4 : budgetOk special fee4 (fun _ => 0) 22 := by decide +kernel
theorem rows4 : rowBound special fee4 (fun _ => 0) w4 5 := by decide +kernel
theorem pairs4 : pairBound special w4 4 := by decide +kernel

theorem bound4 (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    q*4 ≤ k*5 + 22 := weighted h hb hp budget4 rows4 pairs4

def fee6 : Sub → ℕ := dig 237688129372796151388052668416
def w6 : Sub → Col → ℕ := weight 1197640934056289175391863989903755722035496840597840713764525583774602751292540861773315662340676536562165722765057801660623869086014183553900906217769985881592128006794176755560716697066274816

theorem budget6 : budgetOk special fee6 (fun _ => 0) 36 := by decide +kernel
theorem rows6 : rowBound special fee6 (fun _ => 0) w6 7 := by decide +kernel
theorem pairs6 : pairBound special w6 6 := by decide +kernel

theorem bound6 (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    q*6 ≤ k*7 + 36 := weighted h hb hp budget6 rows6 pairs6

def fee8 : Sub → ℕ := dig 316917505830395056946220654592
def w8 : Sub → Col → ℕ := weight 1501803641893619277749080835261234956223217783391964185957633515295495782383317323157384160804188495255721456324466890951082761355402413896172190075708972794561432036642394483755182167630544896

theorem budget8 : budgetOk special fee8 (fun _ => 0) 52 := by decide +kernel
theorem rows8 : rowBound special fee8 (fun _ => 0) w8 9 := by decide +kernel
theorem pairs8 : pairBound special w8 8 := by decide +kernel

theorem bound8 (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    q*8 ≤ k*9 + 52 := weighted h hb hp budget8 rows8 pairs8

theorem tight_rows : ∀ T ∈ allSets, Admitted special T →
    ∀ b ∈ T.powerset, b.card = 1 ∨ b.card = 2 →
      (∑ i ∈ T \ b, w8 T i) + (if ¬Whole T then 1 else 0) ≤
      (if b.card = 1 then 9 else fee8 b) := by decide +kernel

theorem tight_pair : ∀ T ∈ allSets, Whole T → ∀ i ∈ T,
    ∀ U ∈ allSets, Whole U → ∀ j ∈ U, w8 T i + w8 U j = 8 →
      Allowed special T i U j → j ∉ T ∧ i ∉ U := by decide +kernel

theorem fee8_total : (∑ b ∈ subsets 2, fee8 b) = 52 := by decide +kernel

theorem total8 (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    (∑ r, ∑ i ∈ S r \ B r, w8 (S r) i) + badCount S ≤ k*9 + 52 := by
  have hh (r : Fin (k+10)) (_ : r ∈ (univ : Finset (Fin (k+10)))) :=
    tight_rows _ (mem_allSets _) (hp.admitted r) (B r) (mem_powerset.mpr (h.sub r)) (hb.shape r)
  have ht := sum_le_sum hh
  rw [sum_add_distrib, ← sum_filter] at ht
  have hf := hb.prices fee8 9
  rw [fee8_total] at hf
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at ht
  unfold badCount
  omega

theorem stability (h : Valid B S E) (hb : Frame B) (hp : Matches S special) :
    8*q + badCount S ≤ 52+9*k := by
  have he := hp.edge_charge h hb pairs8
  have ht := total8 h hb hp
  omega

theorem all_whole (hs : badCount S = 0) (r : Fin (k+10)) : Whole (S r) := by
  by_contra hn
  have hp : 0 < badCount S := card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  omega

theorem rule (h : Valid B S E) (hb : Frame B) (hp : Matches S special)
    (he : 8*q = 52+9*k) : BlockRule S E := by
  have hcount := stability h hb hp
  have hw := all_whole (S := S) (by omega)
  let W (a : Fin q) := w8 (S (E (a,false)).1) (E (a,false)).2 +
                       w8 (S (E (a,true)).1) (E (a,true)).2
  have hlo (a : Fin q) (_ : a ∈ (univ : Finset (Fin q))) : 8 ≤ W a :=
    (pairs8 _ (mem_allSets _) (h.support_large hb (a,false)) (hp.admitted _)
            _ (h.endpoint (a,false))
            _ (mem_allSets _) (h.support_large hb (a,true)) (hp.admitted _)
            _ (h.endpoint (a,true))).resolve_right (not_not.mpr (hp.allowed h hb a))
  have hsum : (∑ _a : Fin q, 8) = ∑ a, W a := by
    apply Nat.le_antisymm (sum_le_sum hlo)
    have ht := total8 h hb hp
    have hg := h.sum_edges (fun u => w8 (S u.1) u.2)
    simp only at hg
    rw [hg] at ht
    change (∑ a, W a) + badCount S ≤ k*9+52 at ht
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    omega
  intro a
  have hW := (sum_eq_sum_iff_of_le hlo).mp hsum a (mem_univ a)
  exact tight_pair _ (mem_allSets _) (hw _) _ (h.endpoint (a,false))
    _ (mem_allSets _) (hw _) _ (h.endpoint (a,true)) hW.symm (hp.allowed h hb a)

end Block
end WidthFive
