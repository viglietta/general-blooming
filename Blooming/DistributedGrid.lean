import DistributedSignal
import SparseBladeBound
import DistributedCount

noncomputable section
namespace FreeNet.Distributed
open SaddleMount
open scoped Classical
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V]
variable (G : Network E V) (j₀ : V) (key : E)

theorem rect_bands (l : L (X E V)) (k : R (Y E V)) :
    bounded (fstBand (rect G j₀ key l k)) ∧ bounded (sndBand (rect G j₀ key l k)) := by
  rcases l with (i|⟨m,c⟩)|_|_|_|_|_ <;> rcases k with (j|⟨n,b⟩)|_|_|_
  · exact FreeNet.rect_bands G j₀ (.x i) (.b j)
  all_goals simp only [rect]
  all_goals try split_ifs
  all_goals norm_num [fstBand,sndBand,bounded,full,top,bot,low]
  all_goals try cases c
  all_goals try cases b
  all_goals norm_num [wall,top,bot]

structure Valid (F : Grid (X E V) (Y E V)) : Prop where
  small : Pair.Small F.r
  im : F.imax+1 ≤ 1/F.r
  jm : F.jmax+1 ≤ 1/F.r
  hm : ∀ l, |F.m l| ≤ 3
  hn : ∀ k, |F.n k| ≤ 3
  design : ∀ l k, (F.face l k).Design F.r
  rows : ∀ l k, 1 ≤ (F.face l k).i ∧ (F.face l k).i ≤ F.imax
  cols : ∀ l k, 1 ≤ (F.face l k).j ∧ (F.face l k).j ≤ F.jmax
  left : ∀ l k k', k' ≠ k → (F.face l k).OtherLeft (F.face l k')
  right : ∀ l k l', l' ≠ l → (F.face l k).OtherRight (F.face l' k)
  table : ∀ l k, rect G j₀ key l k =
    if (F.face l k).tested then some ((F.face l k).A,(F.face l k).B) else none

variable (d : Layout (X E V) (Y E V))

def grid : Grid (X E V) (Y E V) where
  r := d.r
  imax := d.imax
  jmax := d.jmax
  m l := (Pair.axisL d.r (d.A l)).sq
  n k := (Pair.axisR d.r (d.B k)).sq
  face l k := Pair.mount d.r (d.row l) (d.col k) (d.A l) (d.B k)
    (fstBand (rect G j₀ key l k)) (sndBand (rect G j₀ key l k)) (rect G j₀ key l k).isSome

theorem valid : Valid G j₀ key (grid G j₀ key d) := by
  have site := fun l k => Pair.mounted d.small
    (i := d.row l) (by rw [abs_of_pos (by linarith [(d.rows l).1])]; linarith [d.rows l,d.im])
    (j := d.col k) (by rw [abs_of_pos (by linarith [(d.cols k).1])]; linarith [d.cols k,d.jm])
    (d.ha l).1 (d.ha l).2 (d.hb k).1 (d.hb k).2
    (fstBand (rect G j₀ key l k)) (sndBand (rect G j₀ key l k)) (rect G j₀ key l k).isSome
  refine ⟨d.small,d.im,d.jm,fun l => (site l .g).2.1,fun k => (site .s k).2.2,
    fun l k => (site l k).1,fun l _ => d.rows l,fun _ k => d.cols k,?_,?_,?_⟩
  · intro l k k' ne
    refine ⟨rfl,rfl,?_,d.right k k' ne,rfl,rfl,(rect_bands G j₀ key l k').2.1⟩
    simp only [grid,Pair.mount]
    ring
  · intro l k l' ne
    refine ⟨rfl,rfl,?_,d.left l l' ne,rfl,rfl,(rect_bands G j₀ key l' k).1.1⟩
    simp only [grid,Pair.mount]
    ring
  · intro l k
    simp only [grid,Pair.mount]
    suffices ∀ x : Box, x = if x.isSome then some (fstBand x,sndBand x) else none from this _
    intro x
    cases x with
    | none => rfl
    | some b => cases b; rfl

#print axioms valid
end FreeNet.Distributed
