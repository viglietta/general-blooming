import BitGridOrbit
import PolygonOutput

namespace FreeNet.BitGrid
open SaddlePolygon SaddleMount

macro "heightCalc" : tactic =>
  `(tactic| (
    apply Height.mono
    · repeat' first
        | assumption
        | exact Height.zero
        | exact Height.one
        | exact Height.two
        | exact Height.numeral 4
        | exact Height.numeral 32
        | apply Height.numeral
        | apply Height.neg
        | apply Height.pow
        | apply Height.sub
        | apply Height.add
        | apply Height.div
        | apply Height.mul
    · first | decide | omega))

def SmallBand (B : Band) := Height 4 B.lo ∧ Height 4 B.hi

theorem gate_height {E : Type} (g : Gate E) (i : E) {B : Band} (h : g.band i = some B) :
    SmallBand B := by
  classical
  cases g <;> simp only [Gate.band] at h
  all_goals try split_ifs at h
  all_goals cases h
  all_goals simp only [SmallBand,full]; constructor <;> heightCalc

theorem box_height {E F : Type} (G : Network E F) (j₀ : F) (l : L E) (k : R F) :
    SmallBand (fstBand (G.rect j₀ l k)) ∧ SmallBand (sndBand (G.rect j₀ l k)) := by
  classical
  cases l <;> cases k <;> simp only [Network.rect]
  case x.b i j =>
    cases hb : (G.gate j).band i with
    | none =>
      simp only [fstBand,sndBand,SmallBand,full]
      repeat' apply And.intro
      all_goals heightCalc
    | some B =>
      refine ⟨?_,gate_height _ _ hb⟩
      cases G.pos j i <;> simp only [fstBand,bad,low,SmallBand] <;> constructor <;> heightCalc
  all_goals try split
  all_goals simp only [fstBand,sndBand,SmallBand,full,top,bot,low]
  all_goals repeat' apply And.intro
  all_goals heightCalc

def LineBound (b : ℕ) (g : Line) := Height b g.m ∧ Height b g.b
def lineCost (b : ℕ) := 150*b+60

theorem support_height {b : ℕ} {p : Pair} {h k i : ℝ} {J : Band}
    (hl : Height (b*20) p.L) (hd : Height (b*24) p.D) (hh : Height (24*b+1) h)
    (hk : Height (21*b+1) k) (hi : Height b i) (hj : SmallBand J) (t : Fin 3) :
    LineBound (lineCost b) (SaddlePolygon.support p h k i J t) := by
  obtain ⟨a,c⟩ := hj
  unfold SaddlePolygon.support lineCost
  split_ifs <;> simp only [LineBound,Pair.g] <;> constructor <;> heightCalc

variable {E F : Type} [Fintype E] [Fintype F]

theorem row_height (l : L E) : Height (cost E F) ((rig E F).row l) :=
  index (E:=E) (F:=F) (.inl l)
theorem col_height (k : R F) : Height (cost E F) ((rig E F).col k) :=
  index (E:=E) (F:=F) (.inr k)
theorem coeffL (l : L E) : Height (cost E F) ((rig E F).A l) :=
  (data (E:=E) (F:=F) (.inl l)).2
theorem coeffR (k : R F) : Height (cost E F) ((rig E F).B k) :=
  (data (E:=E) (F:=F) (.inr k)).2

theorem im_height : Height (cost E F) (rig E F).imax :=
  (index_height (Nat.le_add_right (Fintype.card (L E)) (Fintype.card (R F)))).mono (short _)
theorem jm_height : Height (cost E F) (rig E F).jmax :=
  (index_height (Nat.le_add_left (Fintype.card (R F)) (Fintype.card (L E)))).mono (short _)

theorem row_line (G : Network E F) (j₀ : F) (l : L E) (j : R F × Fin 3) :
    LineBound (lineCost (cost E F)) (rowLines (rig E F) G j₀ l j) := by
  have hr : Height (cost E F) (rig E F).r := scalar
  have hi := row_height (F:=F) l
  have hj := col_height (E:=E) j.1
  apply support_height _ _ _ _ _ (box_height G j₀ l j.1).2
  all_goals simp only [Layout.build,Pair.mount]; heightCalc

theorem col_line (G : Network E F) (j₀ : F) (k : R F) (i : L E × Fin 3) :
    LineBound (lineCost (cost E F)) (colLines (rig E F) G j₀ k i) := by
  have hr : Height (cost E F) (rig E F).r := scalar
  have hi := row_height (F:=F) i.1
  have hj := col_height (E:=E) k
  apply support_height _ _ _ _ _ (box_height G j₀ i.1 k).1
  all_goals simp only [Layout.build,Pair.mount]; heightCalc

end FreeNet.BitGrid
