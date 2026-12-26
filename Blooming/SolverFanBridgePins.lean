import SolverFanBridgeCells

noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 260000

open Blade.Joint (Corner starts)
open Deform (Gap)
open Growth.Cover (hinges)
open Relation
open FanSample.Deck (vertices)
open Output (data)
variable {n : ℕ} {I : SingleCut.Instance n} {q : Casing.Site I → Point}
    {f g : Skin I → Face} {D : Type}

namespace Drawing

theorem walk {E : Type} {R : D → D → Prop} {T : E → E → Prop}
    (e : D → E) (step : ∀ {i j}, R i j → T (e i) (e j))
    {i j : D} (a : ReflTransGen R i j) : ReflTransGen T (e i) (e j) := by
  induction a with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (step h)

theorem pinned (u : SoundPair I f g) {i j : Skin I} {p p' : Point × Point}
    (a : p ∈ data f g i) (c : p' ∈ data f g j) (e : p.2 = p'.2) :
    p = p' ∧ ReflTransGen (attached (data f g) p) i j := by
  obtain ⟨q,b,⟨d,l,h⟩,rfl⟩ := u.developed
  obtain ⟨k,m,rfl⟩ := at_end b i a
  obtain ⟨k',m',rfl⟩ := at_end b j c
  have z : k = k' := h.vertex l
    (Set.mem_range_self i) (Set.mem_range_self j)
    (by rw [Growth.Cover.actual]; exact m) (by rw [Growth.Cover.actual]; exact m') e
  subst k'
  refine ⟨rfl,?_⟩
  have axes := u.axes
  let F := data f (Book.Development.Address.terminal b.linkage f)
  refine walk (T:=attached F (q (Casing.sew I k),landing b k)) id ?_
    (Growth.Cover.pins I k i j m m')
  intro x y w
  refine ⟨?_,at_corner b x w.2.1,at_corner b y w.2.2⟩
  unfold F
  rw [adj_eq,axes]
  exact w.1

theorem flat_meet (u : SoundPair I f g) (i j : Skin I) :
    outline (data f g) i ∩ outline (data f g) j ⊆
      convexHull ℝ (stops (data f g) i ∩ stops (data f g) j) := by
  obtain ⟨q,b,h,rfl⟩ := u.developed
  rw [outline,outline,stop_eq,stop_eq]
  rw [← closedTriangle,← closedTriangle,cut_contact b h]
  apply convexHull_mono
  rintro _ ⟨k,w,rfl⟩
  refine ⟨?_,?_⟩
  · rw [← stop_eq (f:=f)]
    exact ⟨_,at_corner b i w.1,rfl⟩
  rw [← stop_eq (f:=f)]
  exact ⟨_,at_corner b j w.2,rfl⟩

#print axioms pinned
#print axioms flat_meet
end Drawing
end TriangleTree.SmallTest
