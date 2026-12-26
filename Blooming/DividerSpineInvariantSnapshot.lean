import DividerMotionDrawing

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs
open SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}

abbrev FreeSides (A : Panel q B → Plate μ t) :=
    Σ i, {k // 0 < ((A i).K k).shift}

structure Snapshot (m : B → Support q) (μ t : ℝ) where
  plate : Panel q B → Plate μ t
  bridge : FreeSides plate
  hub : bridge.1 = Sum.inl none
  frame : Point ≃ₜ Point
  last : Panel q B → Bool → Point → Point

namespace Snapshot
variable (U V : Snapshot m μ t)

theorem eq (a : U.plate = V.plate)
    (e : U.bridge.2.val.val = V.bridge.2.val.val)
    (f : U.frame = V.frame) (s : U.last = V.last) : U = V := by
  rcases U with ⟨p,⟨i,k,hk⟩,hi,l,d⟩
  rcases V with ⟨p',⟨i',k',hk'⟩,hi',l',d'⟩
  dsimp only at a e f s hi hi'
  subst p' l' d' i i'
  obtain rfl := Fin.ext e
  rfl

def layout : Layout q B (FreeSides U.plate) where
  mount := m
  owner := Sigma.fst
  bridge := U.bridge
  atHub := U.hub
  split _ := false

def unpack : U.layout.Face → Σ i, (U.plate i).Face
  | .inl (false,i) => ⟨i,.front⟩
  | .inl (true,i) => ⟨i,.back⟩
  | .inr (.inl ⟨i,k,h⟩) => ⟨i,.strip k h⟩
  | .inr (.inr z) => False.elim (Bool.false_ne_true z.property)

def solid := ⋃ i, (U.plate i).physical '' cell (U.plate i).K
def polygon (d : U.layout.Face) := (U.unpack d).2.polygon

def atNet {i : Panel q B} (p : (U.plate i).Mark) :=
  let w := ((U.plate U.bridge.1).K U.bridge.2.val).shift
  U.frame.symm (Dock.last w t (U.frame (U.last i p.rear (p.openAt 0))) 2)

def net (d : U.layout.Face) : Point → Point := (U.unpack d).2.eval (fun p => U.atNet p)

def draw (d : U.layout.Face) (P : Point) : ℝ × ℝ :=
  ((U.frame (U.net d P)).1,(U.frame (U.net d P)).2.2)

end Snapshot

namespace Actual
variable {T R : Tree (Panel q B) μ t} (X : Actual m T) (Y : Actual m R)

def snapshot : Snapshot m μ t where
  plate := T.plate
  bridge := X.layout.bridge
  hub := X.hub
  frame := X.dock.frame
  last i rear := DividerMotion.run t rear 1 (T.path i)

theorem unpack_eq (d : X.layout.Face) : X.unpack d = X.snapshot.unpack d := by
  rcases d with ⟨(_|_),i⟩|⟨i,k,h⟩|z
  · rfl
  · rfl
  · rfl
  · exact (Bool.false_ne_true z.property).elim

theorem polygon_eq (d : X.layout.Face) : X.polygon d = X.snapshot.polygon d := by
  unfold polygon
  rw [X.unpack_eq]
  rfl

theorem net_eq (d : X.layout.Face) : X.net d = X.snapshot.net d := by
  unfold net
  rw [X.unpack_eq]
  rfl

theorem draw_eq (d : X.layout.Face) : X.draw d = X.snapshot.draw d := by
  funext P
  unfold draw
  rw [X.net_eq]
  rfl

structure SameInput (X : Actual m T) (Y : Actual m R) where
  label : X.layout.Face ≃ Y.layout.Face
  solid : T.solid = R.solid
  skin : T.skin = R.skin
  base : ∀ r i, label (X.layout.base r i) = Y.layout.base r i
  kept : ∀ d e, X.layout.Keeps d e ↔ Y.layout.Keeps (label d) (label e)
  polygon : ∀ d, X.polygon d = Y.polygon (label d)
  net : ∀ d, X.net d = Y.net (label d)
  draw : ∀ d, X.draw d = Y.draw (label d)

theorem same_of_snapshot (h : X.snapshot = Y.snapshot) : Nonempty (X.SameInput Y) := by
  have general (U V : Snapshot m μ t) (e : U = V) :
      ∃ f : U.layout.Face ≃ V.layout.Face,
      (∀ r i, f (U.layout.base r i) = V.layout.base r i) ∧
      (∀ d e, U.layout.Keeps d e ↔ V.layout.Keeps (f d) (f e)) ∧
      (∀ d, U.polygon d = V.polygon (f d)) ∧
      (∀ d, U.net d = V.net (f d)) ∧
      (∀ d, U.draw d = V.draw (f d)) := by
    subst V
    exact ⟨Equiv.refl _,fun _ _ => rfl,fun _ _ => .rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨f,b,k,c,n,a⟩ := general _ _ h
  have p (d : X.layout.Face) : X.polygon d = Y.polygon (f d) :=
    (X.polygon_eq d).trans ((c d).trans (Y.polygon_eq _).symm)
  have sk : T.skin = R.skin := by
    rw [← X.all_skin,← Y.all_skin]
    simp_rw [p]
    exact f.surjective.iUnion_comp Y.polygon
  exact ⟨⟨f,congrArg Snapshot.solid h,sk,b,k,p,
    fun d => (X.net_eq d).trans ((n d).trans (Y.net_eq _).symm),
    fun d => (X.draw_eq d).trans ((a d).trans (Y.draw_eq _).symm)⟩⟩

#print axioms same_of_snapshot
end Actual
end FreeNet.Distributed.DividerTree.Slabs
