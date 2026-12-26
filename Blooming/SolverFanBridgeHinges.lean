import SolverFanBridgeIntrinsic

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
variable {F : FiniteDrawing.Data D} (w : Genuine F) {i j : D}

theorem to_outline {p : Point × Point} (a : p ∈ F i) : p.2 ∈ outline F i :=
  subset_convexHull ℝ _ ⟨p,a,rfl⟩

include w

theorem Genuine.common_vertex {z : Point} (a : z ∈ stops F i) (b : z ∈ stops F j) :
    ∃ p : Point × Point, p.2 = z ∧ p ∈ F i ∧ p ∈ F j ∧
      ReflTransGen (attached F p) i j := by
  obtain ⟨p,h,rfl⟩ := a
  obtain ⟨q,k,e⟩ := b
  obtain ⟨rfl,t⟩ := w.pins i j p h q k e.symm
  exact ⟨_,rfl,h,k,t⟩

theorem Genuine.off_edge (a : i ≠ j) (b : ¬ adjacent F i j)
    {z : Point} (h : z ∈ outline F i ∩ outline F j) :
    ∃ p : Point × Point, p.2 = z ∧ p ∈ F i ∧ p ∈ F j ∧
      ReflTransGen (attached F p) i j := by
  have t := w.developed i j h
  rcases (stops F i ∩ stops F j).eq_empty_or_nonempty with k|⟨x,k⟩
  · simp [k] at t
  have e : x = z := by
    by_contra ne
    exact b ⟨a,x,z,ne,⟨subset_convexHull ℝ _ k.1,subset_convexHull ℝ _ k.2⟩,h⟩
  subst z
  exact w.common_vertex k.1 k.2

theorem Genuine.hinge_iff :
    adjacent F i j ↔ i ≠ j ∧
      Growth.edge (↑(F i) : Set (Point × Point)) (↑(F j) : Set (Point × Point)) := by
  constructor
  · rintro ⟨a,x,y,n,h,k⟩
    have e : Growth.edge (stops F i) (stops F j) := by
      by_contra ne
      have l := w.developed i j h
      have r := w.developed i j k
      rcases (stops F i ∩ stops F j).eq_empty_or_nonempty with t|⟨z,t⟩
      · simp [t] at l
      have g : stops F i ∩ stops F j = {z} := Set.Subset.antisymm
        (fun u m => Classical.byContradiction (fun o => ne ⟨u,z,o,m,t⟩))
        (Set.singleton_subset_iff.mpr t)
      simp only [g,convexHull_singleton,Set.mem_singleton_iff] at l r
      exact n (l.trans r.symm)
    obtain ⟨u,v,o,l,r⟩ := e
    obtain ⟨p,rfl,m,s,_⟩ := w.common_vertex l.1 l.2
    obtain ⟨q,rfl,t,z,_⟩ := w.common_vertex r.1 r.2
    exact ⟨a,p,q,fun e => o (congrArg Prod.snd e),⟨m,s⟩,⟨t,z⟩⟩
  rintro ⟨a,p,q,h,⟨m,s⟩,⟨t,z⟩⟩
  exact ⟨a,p.2,q.2,fun e => h (w.pins i j _ m _ z e).1,
    ⟨to_outline m,to_outline s⟩,⟨to_outline t,to_outline z⟩⟩

#print axioms Genuine.off_edge
#print axioms Genuine.hinge_iff
end Drawing
end TriangleTree.SmallTest
