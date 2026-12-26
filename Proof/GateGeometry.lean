import GateGeoContact
import GateProblem
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}

open Set ActualFaces DividerMotion

variable {α : Type} {D : Data α} {i j k : α} {x y : Point}

theorem Surface.vertex (h : Surface D) :
    x ∈ corners D i ↔ IsCorner (polygon D i) x := by
  change x ∈ (↑(corners D i) : Set Point) ↔ _
  rw [corner_set]
  exact ⟨h.extreme _ _, fun c => SparseSides.extremal_mem c⟩

theorem Surface.incident (h : Surface D) (a : x ∈ corners D i) (m : x ∈ polygon D j) :
    x ∈ corners D j := by
  by_cases n : i = j
  · exact n ▸ a
  have u := h.vertex.mp a
  have k : x ∈ polygon D i ∩ polygon D j := ⟨u.1,m⟩
  rcases (h.exactJoint _ _ n).2.2 with e|⟨p,e,_,v⟩|⟨p,q,_,e,s,t,v,w,_⟩
  · rw [e] at k
    contradiction
  · rw [e,mem_singleton_iff] at k
    exact h.vertex.mpr (k.symm ▸ v)
  rw [e] at k
  rcases extreme_edge u k s.1 t.1 with rfl|rfl
  · exact h.vertex.mpr v
  exact h.vertex.mpr w

theorem Surface.physical_joint (h : Surface D) (n : i ≠ j) :
    joint D i j ↔ (polygon D i ∩ polygon D j).Nontrivial := by
  constructor
  · intro e
    obtain ⟨p,a,q,b,g⟩ := Finset.one_lt_card.mp e.2
    have v {r} (u : r ∈ common D i j) : r ∈ polygon D i ∩ polygon D j :=
      ⟨(h.vertex.mp (Finset.mem_inter.mp u).1).1,(h.vertex.mp (Finset.mem_inter.mp u).2).1⟩
    exact ⟨p,v a,q,v b,g⟩
  intro a
  by_contra u
  have b := (small_joint n).mp u
  have c := folded_cover (h.exactJoint _ _ n)
  have e := convexHull_min Subset.rfl (Set.Subsingleton.convex (𝕜:=ℝ) b)
  exact a.not_subsingleton (fun _ p _ q => b (e (c p)) (e (c q)))

theorem Surface.shared_side (h : Surface D) (n : i ≠ j)
    (a : x ∈ common D i j) (b : y ∈ common D i j) (v : x ≠ y) :
    common D i j = {x,y} ∧ polygon D i ∩ polygon D j = edge x y := by
  have c := h.vertex.mp (Finset.mem_inter.mp a).1
  have d := h.vertex.mp (Finset.mem_inter.mp b).1
  have s := edge_of_two (h.exactJoint i j n) v c d
    (h.vertex.mp (Finset.mem_inter.mp a).2).1 (h.vertex.mp (Finset.mem_inter.mp b).2).1
  refine ⟨?_,s⟩
  ext z
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro l
    have g := h.vertex.mp (Finset.mem_inter.mp l).1
    exact extreme_edge g (by rw [←s]; exact ⟨g.1,(h.vertex.mp (Finset.mem_inter.mp l).2).1⟩) c.1 d.1
  rintro (rfl|rfl)
  · exact a
  exact b

theorem Surface.hinge_joint (h : Surface D) (b : Net D) (e : hinge D i j) : joint D i j := by
  obtain ⟨p,_,_,q,_,_,n,_,u,_⟩ := h.shared_seam b e
  apply (h.physical_joint e.1).mpr
  rw [u]
  exact ⟨_,(edge_ends _ _).1,_,(edge_ends _ _).2,n⟩

theorem Surface.connected (h : Surface D) (b : Net D) (i j : α) :
    Relation.ReflTransGen (joint D) i j := by
  induction b.connected i j with
  | refl => exact .refl
  | tail _ a ih => exact .tail ih (h.hinge_joint b a)

variable [Fintype α]

theorem Surface.incidence_count (h : Surface D) (a : x ∈ corners D i) :
    degree D x = {j | x ∈ polygon D j}.ncard := by
  unfold degree
  rw [←Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,mem_setOf_eq]
  exact ⟨fun c => (h.vertex.mp c).1,h.incident a⟩

theorem Surface.no_third (h : Surface D) (u : Sphere D)
    (a : joint D i j) (b : joint D i k)
    (c : x ∈ common D i j) (d : y ∈ common D i j)
    (e : x ∈ common D i k) (f : y ∈ common D i k) (v : x ≠ y) : j = k :=
  u.pairs i j k a b ((h.shared_side a.1 c d v).1.trans (h.shared_side b.1 e f v).1.symm)

#print axioms Surface.connected
#print axioms Surface.no_third
#print axioms Surface.incidence_count
end ContinuousBlooming.Drawings.Integer.Gate
end
