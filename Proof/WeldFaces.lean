import WeldValid
import WeldInterior

noncomputable section
namespace Welded
open SaddleShell FiniteDrawing
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open ContinuousBlooming.Drawings.Integer.Gate (corners)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def sameFace (f : File) : Rows f → Rows f → Prop :=
  Relation.ReflTransGen (seam f)

def interiorPoint (f : File) (i : Rows f) (P : Point) : Prop :=
  ∀ k, P ∈ polygon (solid f) k → sameFace f i k

variable {f : File} {r : ContactPolicy} {i : Rows f} {P : Point}

theorem Valid.whole_interior (h : Valid f) (hp : P ∈ polygon (solid f) i) :
    interiorPoint f i P ↔ inner f i P := by
  constructor
  · intro a k hk
    by_cases n : i = k
    · exact Or.inl n.symm
    refine Or.inr ⟨⟨n,?_⟩,?_⟩
    · have m : P ∈ polygon (solid f) i ∩ polygon (solid f) k := ⟨hp,hk⟩
      rcases (h.exactJoint i k n).2.2 with e|⟨x,e,c,_⟩|⟨x,y,v,_,b,u,d,l,_⟩
      · rw [e] at m
        exact m.elim
      · rw [e,Set.mem_singleton_iff] at m
        subst x
        exact (h.patch_not_corner a (h.cornerAt.mpr c)).elim
      exact Finset.one_lt_card.mpr ⟨x,Finset.mem_inter.mpr ⟨h.cornerAt.mpr b,h.cornerAt.mpr d⟩,
        y,Finset.mem_inter.mpr ⟨h.cornerAt.mpr u,h.cornerAt.mpr l⟩,v⟩
    obtain ⟨U,V,uv,pl⟩ := patch_planar h i
    refine ⟨U,V,uv,?_⟩
    rintro X (x|x)
    · exact pl X ⟨i,.refl,x⟩
    exact pl X ⟨k,a k hk,x⟩
  intro a k hk
  rcases a k hk with rfl|e
  · exact Relation.ReflTransGen.refl
  exact Relation.ReflTransGen.single e

theorem Valid.interior_iff (h : Valid f) (hp : P ∈ polygon (solid f) i) :
    interiorPoint f i P ↔ single (solid f) P i ∨ ∃ j, seam f i j ∧ openSide f i j P :=
  (h.whole_interior hp).trans (h.inner_iff hp)

def FaceConditions {f : File} {r : ContactPolicy} (M : Motion (solid f) r) : Prop :=
  ∀ t ∈ Corner.Time,
    (∀ i j, sameFace f i j →
      ∀ P ∈ polygon (solid f) i, ∀ Q ∈ polygon (solid f) j,
        sqDist (M.send i P t) (M.send j Q t) = sqDist P Q) ∧
    (∀ i j, ∀ P ∈ polygon (solid f) i, ∀ Q ∈ polygon (solid f) j,
      interiorPoint f i P → interiorPoint f j Q → M.send i P t = M.send j Q t → P = Q)

theorem face_iff (h : Valid f) (M : Motion (solid f) r) :
    Extra (f:=f) M ↔ FaceConditions (f:=f) M := by
  constructor
  · intro g t ht
    refine ⟨fun _ _ a => patch_rigid h g a t ht,?_⟩
    intro i j P hp Q hq a b
    exact (g t ht).2 i j P hp Q hq ((h.whole_interior hp).mp a) ((h.whole_interior hq).mp b)
  intro g t ht
  refine ⟨fun i j a => (g t ht).1 i j (Relation.ReflTransGen.single a),?_⟩
  intro i j P hp Q hq a b
  exact (g t ht).2 i j P hp Q hq ((h.whole_interior hp).mpr a) ((h.whole_interior hq).mpr b)

theorem face_decision (r : ContactPolicy) (b : Bool) (f : File) :
    problem r b (code f) ↔ Valid f ∧
      ∃ M : Motion (solid f) r, FaceConditions (f:=f) M ∧ (b = true → M.Strict) := by
  rw [decision]
  apply and_congr_right
  intro h
  unfold possible
  exact exists_congr fun M => and_congr (face_iff h M) Iff.rfl

#print axioms face_decision
end Welded
end
