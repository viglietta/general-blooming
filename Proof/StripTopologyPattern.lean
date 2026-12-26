import StripPositivePattern
import StripTopologyWeld
import StripTopologyGood

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open SaddleShell
open SaddleMount.EffectivePlane (Plane lift residual)
open SaddleMount.Strip (world Weld)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip.Positive (Setup)
open Real

def Touch {d : ℕ} (a b : Fin d) := b = step a ∨ b = back a

namespace Order
variable {i : Tile J} {A : Original} (C : Order i A)

theorem touch (e : A.Edge) (b : Bool) : Touch (C.addr e) (C.addr (A.angle e b)) := by
  rcases C.neighbor e b with h|h
  · exact .inl (Fin.ext (h.trans (step_val _).symm))
  have q : C.addr e = step (C.addr (A.angle e b)) := Fin.ext (h.trans (step_val _).symm)
  right
  rw [q,back_step]

theorem hits {e k : A.Edge} (h : Touch (C.addr e) (C.addr k)) :
    ∃ b, A.angle e b = k := by
  have g : C.addr (A.angle e false) ≠ C.addr (A.angle e true) :=
    C.addr.injective.ne ((A.angle_inj e).ne (by decide))
  rcases C.touch e false with u|u <;> rcases C.touch e true with v|v
  · exact (g (u.trans v.symm)).elim
  · rcases h with h|h
    · exact ⟨false,C.addr.injective (u.trans h.symm)⟩
    exact ⟨true,C.addr.injective (v.trans h.symm)⟩
  · rcases h with h|h
    · exact ⟨true,C.addr.injective (v.trans h.symm)⟩
    exact ⟨false,C.addr.injective (u.trans h.symm)⟩
  exact (g (u.trans v.symm)).elim

end Order

namespace Cycle
variable {d : ℕ} (C : Cycle d) (F : Placement)

def EndAt (k : Fin d) (x : Point) := C.spatial F k = x ∨ C.spatial F (step k) = x

theorem end_at (e : (C.original F).Edge) (b : Bool) :
    C.EndAt F (C.addr F e) ((C.original F).corner e b) := by
  have a := C.corners F e
  cases u : C.rev <;> rw [u] at a
  · cases b
    · exact .inl a.1.symm
    exact .inr a.2.symm
  cases b
  · exact .inr a.1.symm
  exact .inl a.2.symm

theorem neighbor_at (e : (C.original F).Edge) (b : Bool) :
    C.EndAt F (C.addr F ((C.original F).angle e b)) ((C.original F).corner e b) := by
  cases b
  · have x := C.end_at F (e-1) true
    have v : (C.original F).corner (e-1) true = (C.original F).corner e false := by
      simp only [Original.corner,ite_true,sub_add_cancel,Bool.false_eq_true,ite_false]
    rw [v] at x
    exact x
  exact C.end_at F (e+1) false

structure Supported (k : Fin d) (c : Plane) : Prop where
  first : residual c (C.spatial F k) = 0
  last : residual c (C.spatial F (step k)) = 0
  inside : ∀ v, residual c (C.spatial F v) ≤ 0

theorem supports {a c : Plane} (f : F.f = world a) (e : (C.original F).Edge)
    (h : C.Supported F (C.addr F e) c) : Seam.Supports (C.original F) e a c := by
  have z (b : Bool) : residual c ((C.original F).corner e b) = 0 := by
    rcases C.end_at F e b with t|t
    · rw [←t]; exact h.first
    rw [←t]; exact h.last
  constructor
  · rw [←f]
    exact z false
  · rw [←f]
    exact z true
  intro v
  rw [←f]
  obtain ⟨j,rfl⟩ := C.vertex.surjective v
  exact h.inside j

end Cycle

namespace Pattern
variable (P : Pattern J)

structure BentRim (a c : Plane) (t : ℚ) (ω : ℝ) : Prop where
  unit : dot c.1 c.1 = 1
  different : c.1 ≠ a.1
  positive : 0 < SaddleMount.Strip.radius a c
  small : ω/2 < SaddleMount.Strip.shift a c t ∧ SaddleMount.Strip.shift a c t < 3*ω/2

structure Cladding (ω : ℝ) (t : ℚ) where
  base : Tile J → Plane
  unit : ∀ i, dot (base i).1 (base i).1 = 1
  frame : ∀ i, (P.frame i).f = world (base i)
  plane : ∀ i, Fin (sideCount J i) → Plane
  supports : ∀ i (k : Fin (sideCount J i)), Free J i k.val → (P.rim i).Supported (P.frame i) k (plane i k)
  localData : ∀ i (k : Fin (sideCount J i)), Free J i k.val → BentRim (base i) (plane i k) t ω
  fresh : ∀ i (k : Fin (sideCount J i)), Free J i k.val →
    (∀ j, ∀ h : (build J).link j i, ¬Touch (inner J j i h) k) →
    SaddleMount.Strip.shift (base i) (plane i k) t = ω
  crossing : ∀ i j, ∀ h : (build J).link i j, ∀ k l,
    Touch (outer J i j h) k → Touch (inner J i j h) l →
    ∀ X, (P.rim i).EndAt (P.frame i) (outer J i j h) X →
    (P.rim i).EndAt (P.frame i) k X →
    (P.rim j).EndAt (P.frame j) (inner J i j h) X →
    (P.rim j).EndAt (P.frame j) l X →
    Weld (base i) (base j) (plane i k) (plane j l)

variable {P} {ω : ℝ} {t : ℚ}

def index (P : Pattern J) (i : Tile J) := (P.assembly.cyclic i).addr

theorem parentEdge (i j : Tile J) (h : (build J).link i j) :
    P.index i (P.assembly.pair i j h).i = outer J i j h :=
  Fin.ext (P.assembly.parentSide i j h)

theorem childEdge (i j : Tile J) (h : (build J).link i j) :
    P.index j (P.assembly.pair i j h).j = inner J i j h :=
  Fin.ext (P.assembly.childSide i j h)

theorem freeEdge (i : Tile J) (e : (P.assembly.surface i).Edge)
    (h : P.assembly.blueprint.hinge i e = none) : Free J i (P.index i e).val :=
  free_iff.mp h

def Cladding.field (H : P.Cladding ω t) : Seam.Field P.assembly.blueprint ω t where
  base := H.base
  frame := H.frame
  plane i e := H.plane i (P.index i e)
  shift i e := SaddleMount.Strip.shift (H.base i) (H.plane i (P.index i e)) t
  range i e f := (H.localData i _ (freeEdge i e f)).small
  fresh i e f g := by
    refine H.fresh _ _ (freeEdge i e f) ?_
    intro j h x
    rw [←childEdge (P:=P)] at x
    obtain ⟨u,r⟩ := (P.assembly.cyclic i).hits x
    let F := P.assembly.pair j i h
    exact g j h (F.ends.symm u) (by
      change (P.assembly.surface i).angle F.j (F.ends (F.ends.symm u)) = _
      rw [Equiv.apply_symm_apply]
      exact r)
  rim i e f := by
    have p := H.localData i _ (freeEdge i e f)
    have h := (P.rim i).supports (P.frame i) (H.frame i) e (H.supports i _ (freeEdge i e f))
    exact Seam.supports_rim h t (H.unit i) p.unit p.different p.positive
  weld i j h b := by
    let F := P.assembly.pair i j h
    have p : P.index i F.i = outer J i j h := parentEdge i j h
    have q : P.index j F.j = inner J i j h := childEdge i j h
    refine H.crossing i j h (P.index i (F.near b)) (P.index j (F.far b)) ?_ ?_
      ((P.assembly.surface i).corner F.i b) ?_ ?_ ?_ ?_
    · rw [←p]
      exact (P.assembly.cyclic i).touch F.i b
    · rw [←q]
      exact (P.assembly.cyclic j).touch F.j (F.ends b)
    · rw [←p]
      exact (P.rim i).end_at (P.frame i) F.i b
    · exact (P.rim i).neighbor_at (P.frame i) F.i b
    · rw [←q,F.matching]
      exact (P.rim j).end_at (P.frame j) F.j (F.ends b)
    rw [F.matching]
    exact (P.rim j).neighbor_at (P.frame j) F.j (F.ends b)

#print axioms Cladding.field
end Pattern

end PairedInteger.Strip.Topology
end
