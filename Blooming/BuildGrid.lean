import Grid
import MountAxes

namespace FreeNet
noncomputable section
variable {E V : Type}
open SaddleMount

def fstBand : Box → Band
  | none => full
  | some (a,_) => a
def sndBand : Box → Band
  | none => full
  | some (_,b) => b

def bounded (a : Band) : Prop := |a.lo| ≤ 4 ∧ a.hi ≤ 4

theorem gate_bands (g : Gate E) (i : E) {B : Band} (h : g.band i = some B) :
    bounded B := by
  classical
  cases g <;> simp only [Gate.band] at h
  all_goals try split_ifs at h
  all_goals cases h
  all_goals norm_num [bounded,full]

theorem rect_bands (G : Network E V) (j₀ : V) (l : L E) (k : R V) :
    bounded (fstBand (G.rect j₀ l k)) ∧ bounded (sndBand (G.rect j₀ l k)) := by
  classical
  cases l <;> cases k <;> simp only [Network.rect]
  case x.b i j =>
    cases hb : (G.gate j).band i with
    | none => norm_num [fstBand,sndBand,bounded,full]
    | some B =>
      refine ⟨?_,gate_bands _ _ hb⟩
      cases G.pos j i <;> norm_num [fstBand, bad, low, bounded]
  all_goals try split
  all_goals norm_num [fstBand,sndBand,bounded,full,top,bot,low]

structure Layout (E V : Type) where
  r : ℝ
  imax : ℝ
  jmax : ℝ
  row : L E → ℝ
  col : R V → ℝ
  A : L E → ℝ
  B : R V → ℝ
  small : Pair.Small r
  im : imax+1 ≤ 1/r
  jm : jmax+1 ≤ 1/r
  rows : ∀ l, 1 ≤ row l ∧ row l ≤ imax
  cols : ∀ k, 1 ≤ col k ∧ col k ≤ jmax
  left : ∀ l l', l' ≠ l → 1 ≤ |row l-row l'|
  right : ∀ k k', k' ≠ k → 1 ≤ |col k-col k'|
  ha : ∀ l, 0 ≤ A l ∧ A l ≤ 2*r^39
  hb : ∀ k, 0 ≤ B k ∧ B k ≤ 2*r^39

namespace Layout
variable (d : Layout E V) (G : Network E V) (j₀ : V)

def build : Grid E V where
  r := d.r
  imax := d.imax
  jmax := d.jmax
  m l := (Pair.axisL d.r (d.A l)).sq
  n k := (Pair.axisR d.r (d.B k)).sq
  face l k := Pair.mount d.r (d.row l) (d.col k) (d.A l) (d.B k)
    (fstBand (G.rect j₀ l k)) (sndBand (G.rect j₀ l k)) (G.rect j₀ l k).isSome

theorem valid : (d.build G j₀).Valid G j₀ := by
  have site := fun l k => Pair.mounted d.small
    (i := d.row l) (by rw [abs_of_pos (by linarith [(d.rows l).1])]; linarith [d.rows l,d.im])
    (j := d.col k) (by rw [abs_of_pos (by linarith [(d.cols k).1])]; linarith [d.cols k,d.jm])
    (d.ha l).1 (d.ha l).2 (d.hb k).1 (d.hb k).2
    (fstBand (G.rect j₀ l k)) (sndBand (G.rect j₀ l k)) (G.rect j₀ l k).isSome
  refine ⟨d.small,d.im,d.jm,fun l => (site l .g).2.1,fun k => (site .s k).2.2,
    fun l k => (site l k).1,fun l _ => d.rows l,fun _ k => d.cols k,?_,?_,?_⟩
  · intro l k k' ne
    refine ⟨rfl,rfl,?_,d.right k k' ne,rfl,rfl,(rect_bands G j₀ l k').2.1⟩
    simp only [build,Pair.mount]
    ring
  · intro l k l' ne
    refine ⟨rfl,rfl,?_,d.left l l' ne,rfl,rfl,(rect_bands G j₀ l' k).1.1⟩
    simp only [build,Pair.mount]
    ring
  · intro l k
    simp only [build,Pair.mount]
    suffices ∀ x : Box, x = if x.isSome then some (fstBand x,sndBand x) else none from this _
    intro x
    cases x with
    | none => rfl
    | some b => cases b; rfl

end Layout
end
end FreeNet
