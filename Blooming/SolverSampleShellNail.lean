import SolverSampleShellNeedle
import SolverFanGapNominal

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

namespace Template
open Casing Quilt
variable (M : Template I) (f : M.Fits μ) (d : M.Room μ)
    {i j : Skin I} {x y : Point} {s t : Set (Cut I)}

include d

theorem locate (a : s ⊆ (net I).corners i) (h : x ∈ hull (M.parked f) s) :
    ∃ v ⊆ sew I '' s, (M.wrap f).Located x v := by
  have u : x ∈ hull (M.wrap f).position (sew I '' s) := by
    rw [hull,image_image]
    exact h
  obtain ⟨v,l,p⟩ := Quilt.reduce u
  refine ⟨v,l,(M.wrap f).records_all (M.closure f (M.apart f d)) i _ _ p (l.trans ?_)⟩
  rw [Cover.actual] at a
  rintro _ ⟨z,e,rfl⟩
  obtain ⟨c,rfl⟩ := a e
  exact ⟨c,rfl⟩

theorem common (a : s ⊆ (net I).corners i) (b : t ⊆ (net I).corners j)
    (h : x ∈ hull (M.parked f) s) (r : x ∈ hull (M.parked f) t) :
    ∃ v ∈ s, ∃ w ∈ t, sew I v = sew I w := by
  obtain ⟨u,g,l⟩ := M.locate f d a h
  obtain ⟨v,k,m⟩ := M.locate f d b r
  obtain ⟨p,q,v⟩ := (M.wrap f).common_site (M.closure f (M.apart f d)) l m
  obtain ⟨i,a',e⟩ := g q
  obtain ⟨j,b',z⟩ := k v
  exact ⟨i,a',j,b',e.trans z.symm⟩

theorem separate_rigid (a : s ⊆ (net I).corners i) (b : t ⊆ (net I).corners j)
    (h : x ∈ hull (M.parked f) s) (r : y ∈ hull (M.parked f) t)
    (apart : Disjoint s t) (same : Bay.ofFace i = Bay.ofFace j) : x ≠ y := by
  rintro rfl
  obtain ⟨v,g,w,k,e⟩ := M.common f d a b h r
  have z := common_station (a g) (b k) same e
  exact Set.disjoint_left.mp apart g (z.symm ▸ k)

theorem minimal (a : s ⊆ (net I).corners i)
    (h : x ∈ hull (M.parked f) s) (m : (M.station f i).leverage x = 0) :
    ∃ v ⊆ s, x ∈ hull (M.parked f) v ∧ ∀ u ∈ v, Casing.index u = 0 := by
  obtain ⟨v,k,p⟩ := Quilt.reduce h
  have e := p.pinned (M.station f i).leverage_test
    (fun z c => by
      rw [M.latch f d (a (k c))]
      cases z <;> simp [Casing.index]) m
  exact ⟨v,k,p.at_hull,fun u g => (M.latch f d (a (k g))).symm.trans (e u g)⟩

theorem separate_fixed (a : s ⊆ (net I).corners i) (b : t ⊆ (net I).corners j)
    (h : x ∈ hull (M.parked f) s) (r : y ∈ hull (M.parked f) t)
    (apart : Disjoint s t) (l : (M.station f i).leverage x = 0)
    (q : (M.station f j).leverage y = 0) : x ≠ y := by
  rintro rfl
  obtain ⟨v,g,p,m⟩ := M.minimal f d a h l
  obtain ⟨w,k,u,n⟩ := M.minimal f d b r q
  obtain ⟨i',a',j',b',e⟩ := M.common f d (g.trans a) (k.trans b) p u
  have z := m i' a'
  have z' := n j' b'
  rcases i' with i'|i'
  · rcases j' with j'|j'
    · have h : i' = j' := e
      subst j'
      exact Set.disjoint_left.mp apart (g a') (k b')
    exact one_ne_zero z'
  exact one_ne_zero z

#print axioms separate_rigid
#print axioms separate_fixed
end Template
end TriangleTree.Book.Jacket
