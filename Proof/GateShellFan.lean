import GateShellRing
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Shell
open SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FreeNet.Distributed.DividerTree (Panel Support)
open FreeNet.Distributed.DividerTree.Slabs (Edges Actual)
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {q : ℕ} {B : Type} {μ t η δ : ℝ} {m : B → Support q}

variable {T : Tree (Panel q B) μ t} (X : Actual m T)
    {p : Point} {r : Bool} {k l : Edges T}


def At (p : Point) :=
  ∃ r : Bool, ∃ k l : Edges T, k ≠ l ∧ FaceRing X.polygon p (X.layout.base r k.1)
    (X.layout.base r l.1) (X.layout.strip k) (X.layout.strip l)

variable {D : Data X.layout.Face} (G : T.Physical) (s : T.Safe 0)
  (v : ∀ i p, p ∈ corners D i ↔ IsCorner (X.polygon i) p)

include v G s
theorem joint_iff (i j) : joint D i j ↔ i ≠ j ∧ touch X.polygon i j := by
  constructor
  · rintro ⟨ne,c⟩
    obtain ⟨p,u,q,w,h⟩ := Finset.one_lt_card.mp c
    obtain ⟨a,b⟩ := Finset.mem_inter.mp u
    obtain ⟨d,e⟩ := Finset.mem_inter.mp w
    exact ⟨ne,fun z => h (z ⟨((v _ _).mp a).1,((v _ _).mp b).1⟩
      ⟨((v _ _).mp d).1,((v _ _).mp e).1⟩)⟩
  rintro ⟨ne,t⟩
  refine ⟨ne,Finset.one_lt_card.mpr ?_⟩
  rcases (X.incidence G s ne).2.2 with h|⟨p,h,_⟩|⟨p,q,n,_,a,b,c,d,_⟩
  · exact (t (by rw [h]; exact Set.subsingleton_empty)).elim
  · exact (t (by rw [h]; exact Set.subsingleton_singleton)).elim
  exact ⟨p,Finset.mem_inter.mpr ⟨(v _ _).mpr a,(v _ _).mpr c⟩,q,
    Finset.mem_inter.mpr ⟨(v _ _).mpr b,(v _ _).mpr d⟩,n⟩

theorem hit (e : ∃ i, IsCorner (X.polygon i) p) (i) : p ∈ corners D i ↔ p ∈ X.polygon i :=
  (v i _).trans ⟨And.left,X.incident_corner G s e i⟩

variable [Fintype B] (a : ∀ p, (∃ i, IsCorner (X.polygon i) p) → At X p)
include a

theorem double (p : Point) (h : p ∈ nodes D) : (rims X D p).card = 2 := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  have e : ∃ i, IsCorner (X.polygon i) p := ⟨_,(v i _).mp hi⟩
  obtain ⟨r,k,l,n,f⟩ := a p e
  apply Finset.card_eq_two.mpr
  refine ⟨k,l,n,?_⟩
  ext u
  simp only [rims,Finset.mem_filter,Finset.mem_univ,true_and,hit X G s v e,f.cover,
    Finset.mem_insert,Finset.mem_singleton]
  simp [FreeNet.Distributed.DividerTree.Layout.strip,FreeNet.Distributed.DividerTree.Layout.base]

theorem twice (i p) (e : p ∈ corners D i) : (star D i p).card = 2 := by
  have c : ∃ u, IsCorner (X.polygon u) p := ⟨_,(v i _).mp e⟩
  obtain ⟨r,k,l,n,f⟩ := a p c
  exact f.twice (by simp [FreeNet.Distributed.DividerTree.Layout.base,FreeNet.Distributed.DividerTree.Layout.strip])
    (by simp [FreeNet.Distributed.DividerTree.Layout.base,FreeNet.Distributed.DividerTree.Layout.strip])
    (by simp [FreeNet.Distributed.DividerTree.Layout.base,FreeNet.Distributed.DividerTree.Layout.strip])
    (by simp [FreeNet.Distributed.DividerTree.Layout.base,FreeNet.Distributed.DividerTree.Layout.strip])
    (by simpa [FreeNet.Distributed.DividerTree.Layout.strip] using n)
    (joint_iff X G s v) (hit X G s v c) i ((v _ _).mp e).1

omit G s [Fintype B] in
theorem pairs (i l k) (e : joint D i l) (u : joint D i k) (z : common D i l = common D i k) : l = k := by
  by_contra n
  obtain ⟨p,w,q,y,t⟩ := Finset.one_lt_card.mp e.2
  have d (v' : Point) (h : v' ∈ common D i l) :
      IsCorner (X.polygon i) v' ∧ (v' ∈ X.polygon i ∩ X.polygon l ∩ X.polygon k) := by
    obtain ⟨f,g⟩ := Finset.mem_inter.mp h
    rw [z] at h
    exact ⟨(v _ _).mp f,⟨((v _ _).mp f).1,((v _ _).mp g).1⟩,
      ((v _ _).mp (Finset.mem_inter.mp h).2).1⟩
  obtain ⟨j,c⟩ := d _ w
  obtain ⟨_,_,_,_,f⟩ := a p ⟨_,j⟩
  exact t ((f.triple e.1 u.1 n c.1.1 c.1.2 c.2) c (d _ y).2)

#print axioms pairs
#print axioms twice
#print axioms double
end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
