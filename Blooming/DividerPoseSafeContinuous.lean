import DividerPoseSafeShift

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {r D₀ : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable (Z : Scheme I) (S : Twelve.Scale I r D₀)

variable {X : Type} [TopologicalSpace X]

namespace Front

theorem put_cont {v : X → Blade I → ℝ} (hv : Continuous v) {z : X → SaddlePolygon.Point}
    (hz : Continuous z) (b : Blade I) :
    Continuous (fun x => coords (put Z S (v x) b (z x))) := by
  rcases b with l|k
  · have ha : Continuous (fun x => v x (.inl l)) := (continuous_apply _).comp hv
    simp only [put,Sum.elim_inl,move,rotate,turn,transform,add,sub,sm,cross,lift,
      leftRef,coords,U,B]
    fun_prop (disch := intro x; exact (chart_pos _ _).ne')
  · have ha : Continuous (fun x => v x (.inr k)) := (continuous_apply _).comp hv
    simp only [put,Sum.elim_inr,move,rotate,turn,transform,add,sub,sm,cross,lift,
      rightRef,coords,U,B]
    fun_prop (disch := intro x; exact (chart_pos _ _).ne')

theorem pivot_cont (d o : V) {a c : X → ℝ} (ha : Continuous a) (hc : Continuous c)
    {p : X → V} (hp : Continuous (fun x => coords (p x))) :
    Continuous (fun x => coords ((Pivot.mk d o (a x) (c x)).move (p x))) := by
  have hx : Continuous (fun x => (p x).x) := hp.fst
  have hy : Continuous (fun x => (p x).y) := hp.snd.fst
  have hz : Continuous (fun x => (p x).z) := hp.snd.snd
  simp only [coords,Pivot.move,add,sub,transform,cross,sm]
  fun_prop

theorem path_cont (L : X → ℕ → Pivot)
    (h : ∀ j, ∀ p : X → V, Continuous (fun x => coords (p x)) →
      Continuous (fun x => coords ((L x j).move (p x))))
    (m : ℕ) {p : X → V} (hp : Continuous (fun x => coords (p x))) :
    Continuous (fun x => coords (SaddleMount.DividerPose.path (L x) m (p x))) := by
  induction m generalizing p with
  | zero => exact hp
  | succ j ih => exact ih (h j p hp)

end Front

namespace Scheme

variable {A : X → Angles I}
    (hs : ∀ j < 2*groups I, Continuous fun x => (A x).sn j)
    (hc : ∀ j < 2*groups I, Continuous fun x => (A x).cs j)

include hs hc

theorem follow_cont (i : DividerTree.Support (groups I)) {p : X → V}
    (hp : Continuous (fun x => coords (p x))) :
    Continuous (fun x => coords (Z.follow S (A x) i (p x))) := by
  rcases i with _|⟨_|_,m⟩
  · exact hp
  · apply Front.path_cont (fun x => (A x).L Z S) _ _ hp
    intro j u hu
    by_cases h : j < 2*groups I ∧ j%2 = 0
    · simp only [Angles.L,dite_eq_left h,Angles.pL,Lever.pivotL]
      exact Front.pivot_cont _ _ (hs _ (by omega)) (hc _ (by omega)) hu
    simp only [Angles.L,dite_eq_right h]
    exact Front.pivot_cont _ _ continuous_const continuous_const hu
  · apply Front.path_cont (fun x => (A x).R Z S) _ _ hp
    intro j u hu
    by_cases h : j < 2*groups I ∧ j%2 = 1
    · simp only [Angles.R,dite_eq_left h,Angles.pR,Lever.pivotR]
      exact Front.pivot_cont _ _ (hs _ (by omega)) (hc _ (by omega)) hu
    simp only [Angles.R,dite_eq_right h]
    exact Front.pivot_cont _ _ continuous_const continuous_const hu

theorem shifted_cont {v : X → Blade I → ℝ} (hv : Continuous v) (i : Tile I)
    {z : X → SaddlePolygon.Point} (hz : Continuous z) :
    Continuous (fun x => Z.shifted S (A x) (v x) i (z x)) := by
  apply Z.follow_cont S hs hc (Z.host i)
  change Continuous (fun x => Z.spatial S (v x) i (z x))
  rcases i with i|b
  · simp only [spatial,Sum.elim_inl,coords,DividerSpine.Chain.onto]
    fun_prop
  · exact Front.put_cont Z S hv hz b

#print axioms shifted_cont
end Scheme
end FreeNet.Distributed.Twelve
