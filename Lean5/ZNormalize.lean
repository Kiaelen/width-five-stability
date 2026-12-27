import ZCertE
import ZRelabel

namespace WidthFive
open Finset

set_option maxHeartbeats 4500000
set_option maxRecDepth 15000

/-- A high four-set fixes four triple counts. The other six are ternary. -/
def Coordinates (p : Sub → ℕ) (a b c d e f : Fin 3) : Prop :=
  p {0,1,2} = 2 ∧ p {0,1,3} = 2 ∧ p {0,2,3} = 2 ∧ p {1,2,3} = 2 ∧
  p {0,1,4} = a.val ∧ p {0,2,4} = b.val ∧ p {0,3,4} = c.val ∧
  p {1,2,4} = d.val ∧ p {1,3,4} = e.val ∧ p {2,3,4} = f.val

instance (p : Sub → ℕ) (a b c d e f : Fin 3) :
    Decidable (Coordinates p a b c d e f) := by unfold Coordinates; infer_instance

theorem triplesF : ∀ U ∈ subsets 3, U = {0,1,2} ∨ U = {0,1,3} ∨ U = {0,2,3} ∨
    U = {1,2,3} ∨ U = {0,1,4} ∨ U = {0,2,4} ∨ U = {0,3,4} ∨
    U = {1,2,4} ∨ U = {1,3,4} ∨ U = {2,3,4} := by decide +kernel

theorem Coordinates.agree {p p' : Sub → ℕ} {a b c d e f : Fin 3}
    (h : Coordinates p a b c d e f) (h' : Coordinates p' a b c d e f)
    (U : Sub) (hu : U.card = 3) : p U = p' U := by
  rcases h with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩
  rcases h' with ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩
  rcases triplesF U (mem_subsets.mpr hu) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a1.trans b1.symm
  · exact a2.trans b2.symm
  · exact a3.trans b3.symm
  · exact a4.trans b4.symm
  · exact a5.trans b5.symm
  · exact a6.trans b6.symm
  · exact a7.trans b7.symm
  · exact a8.trans b8.symm
  · exact a9.trans b9.symm
  · exact a10.trans b10.symm

theorem coordinates_of_high {m : ℕ} {S : Rows m} (h : High S 4) :
    ∃ a b c d e f : Fin 3, Coordinates (profile S) a b c d e f := by
  let t (U : Sub) : Fin 3 := ⟨profile S U, by unfold profile; omega⟩
  refine ⟨t {0,1,4}, t {0,2,4}, t {0,3,4}, t {1,2,4}, t {1,3,4}, t {2,3,4},
    ?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    apply min_eq_left
    exact h _ (by decide) (by decide)

private def rotations : List Perm := [
  (Equiv.refl Col),
  ((Equiv.refl Col).trans (Equiv.swap (2 : Col) 3)),
  ((Equiv.refl Col).trans (Equiv.swap (1 : Col) 2)),
  (((Equiv.refl Col).trans (Equiv.swap (1 : Col) 2)).trans (Equiv.swap (1 : Col) 3)),
  (((Equiv.refl Col).trans (Equiv.swap (1 : Col) 3)).trans (Equiv.swap (2 : Col) 1)),
  ((Equiv.refl Col).trans (Equiv.swap (1 : Col) 3)),
  ((Equiv.refl Col).trans (Equiv.swap (0 : Col) 1)),
  (((Equiv.refl Col).trans (Equiv.swap (0 : Col) 1)).trans (Equiv.swap (2 : Col) 3)),
  (((Equiv.refl Col).trans (Equiv.swap (0 : Col) 1)).trans (Equiv.swap (0 : Col) 2)),
  ((((Equiv.refl Col).trans (Equiv.swap (0 : Col) 1)).trans (Equiv.swap (0 : Col) 2)).trans (Equiv.swap (0 : Col) 3)),
  ((((Equiv.refl Col).trans (Equiv.swap (0 : Col) 1)).trans (Equiv.swap (0 : Col) 3)).trans (Equiv.swap (2 : Col) 0)),
  (((Equiv.refl Col).trans (Equiv.swap (0 : Col) 1)).trans (Equiv.swap (0 : Col) 3)),
  (((Equiv.refl Col).trans (Equiv.swap (0 : Col) 2)).trans (Equiv.swap (1 : Col) 0)),
  ((((Equiv.refl Col).trans (Equiv.swap (0 : Col) 2)).trans (Equiv.swap (1 : Col) 0)).trans (Equiv.swap (1 : Col) 3)),
  ((Equiv.refl Col).trans (Equiv.swap (0 : Col) 2)),
  (((Equiv.refl Col).trans (Equiv.swap (0 : Col) 2)).trans (Equiv.swap (0 : Col) 3)),
  (((Equiv.refl Col).trans (Equiv.swap (0 : Col) 2)).trans (Equiv.swap (1 : Col) 3)),
  ((((Equiv.refl Col).trans (Equiv.swap (0 : Col) 2)).trans (Equiv.swap (1 : Col) 3)).trans (Equiv.swap (0 : Col) 1)),
  ((((Equiv.refl Col).trans (Equiv.swap (0 : Col) 3)).trans (Equiv.swap (1 : Col) 0)).trans (Equiv.swap (2 : Col) 1)),
  (((Equiv.refl Col).trans (Equiv.swap (0 : Col) 3)).trans (Equiv.swap (1 : Col) 0)),
  (((Equiv.refl Col).trans (Equiv.swap (0 : Col) 3)).trans (Equiv.swap (2 : Col) 0)),
  ((Equiv.refl Col).trans (Equiv.swap (0 : Col) 3)),
  ((((Equiv.refl Col).trans (Equiv.swap (0 : Col) 3)).trans (Equiv.swap (1 : Col) 2)).trans (Equiv.swap (1 : Col) 0)),
  (((Equiv.refl Col).trans (Equiv.swap (0 : Col) 3)).trans (Equiv.swap (1 : Col) 2))]

/-- Each 11-bit record specifies a permutation and an index. The following
    check validates the records directly on all ten triple coordinates. -/
private def orbitRecord (a b c d e f : Fin 3) : ℕ :=
  let i := 243*a.val + 81*b.val + 27*c.val + 9*d.val + 3*e.val + f.val
  (2915808666861061667942225847985431825628572929541434990915136836280982100885421067079169596193833440751975144852052758985866949418838588001786713474546595897277143607111528428600110856358780410762148346993434411252445791260013076668185939952302953294312037968387954962382851313657317511864447556538361339366912187490441816143608016078748180953410680587129582616347654467933738857384522876211965425818750841033732827708331800626196577652042196823805160675918934007364525992767411359286076220405584558984271937213988394928857983049434441069190405133076293535455404352362672433458174686197143472016705176136992808002381937949685704871844977992753124867890613175513532412111645216388574004432980121986610474989470345493543700551899242030640193241551935966420630586429647938564122427698309324930635148520127987679653144373236565820019892764653226334180610743800691755458971689165820073772797741361229852509334420116332554472576328098764800993538249230510028355667660343066365773310534056585681061722767070517622644499456765121323285152952476163039483562770787578362601223833215906564427548865429162356749701480691664678555481572997363280050675906877412424550694123188680022307252685600463556388207497282209975423347425660529720051324735938537823614669294864144105340592549286959527034675059098336488251081244470329837579608617189929603693370792421879762897742009265073590672607296246066874825850016370525461279032766979190355096321546085903685041938533970210749124838441484332517004368210480111660458023109264532748570262008259980133543940003683853015667039748002292210390852894859355916406785603136615031659752520291689676501379656365417984238011850552757755447341549339594455217508405834880629077029955633908138099626539051092468852295354338035098872746675524969530481622458610792255996049625904239422029532735937887248659884024511810902843201007507665993545260491950065172928161323500387029134252394616009517051854145783342381124928904459927177514816625323265410521338491947648374630201604048554184703095986545925825373479622771237813389361936960590892800285670957992502896610621070859805522829561007191675631652841388341989287289384481945271375163081007273371277242404943955867786173325008108989642110013636583547340632046031442237444724062797813920815253792009781273008172511713384569595536967312697125498875522059038527991716043748640553299843722688075461211751723121202475664230522188205057147526881769466892289 >>> (11*i)) % 2048

private def representative (r : ℕ) : ℕ :=
  (10384593717220771137670393544835072 :: codeList).getD (r % 66) 0

private def rotation (r : ℕ) : Perm := rotations.getD (r / 66) (Equiv.refl Col)

private def correctOrbit (a b c d e f : Fin 3) : Prop :=
  let r := orbitRecord a b c d e f
  let π := rotation r
  let g := representative r
  (g = 10384593717220771137670393544835072 ∨ g ∈ codeList) ∧
  Coordinates (fun T => dig g (permSet π T)) a b c d e f

private instance (a b c d e f : Fin 3) :
    Decidable (correctOrbit a b c d e f) := by unfold correctOrbit; infer_instance

private theorem orbitCheck : ∀ a b c d e f : Fin 3, correctOrbit a b c d e f := by
  decide +kernel

theorem normalize4 {m : ℕ} {S : Rows m} (h : High S 4) :
    ∃ π : Perm, Matches (permRows π S) special ∨
      ∃ g ∈ codeList, Matches (permRows π S) (dig g) := by
  obtain ⟨a,b,c,d,e,f,hh⟩ := coordinates_of_high h
  let r := orbitRecord a b c d e f
  let π := rotation r
  let g := representative r
  have hh' := orbitCheck a b c d e f
  have hg : g = 10384593717220771137670393544835072 ∨ g ∈ codeList := hh'.1
  have hv : Coordinates (fun T => dig g (permSet π T)) a b c d e f := hh'.2
  have hm : Matches (permRows π S) (dig g) := by
    intro U hU
    have hx := hh.agree hv (permSet π.symm U) ((perm_card π.symm U).trans hU)
    simpa only [perm_inverse] using
      (perm_profile π S (permSet π.symm U)).trans hx
  refine ⟨π, ?_⟩
  rcases hg with hs|hs
  · left
    rw [hs] at hm
    exact hm
  · exact Or.inr ⟨g,hs,hm⟩

theorem normalize {m : ℕ} {S : Rows m} {o : Col} (h : High S o) :
    ∃ π : Perm, Matches (permRows π S) special ∨
      ∃ g ∈ codeList, Matches (permRows π S) (dig g) := by
  have hh := h.permute (Equiv.swap o 4)
  rw [Equiv.swap_apply_left] at hh
  obtain ⟨π,hp⟩ := normalize4 hh
  rw [permRows_comp] at hp
  exact ⟨_,hp⟩

end WidthFive
