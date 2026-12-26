import IntegerTriangleFileMatrix
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Transfer
open SaddleShell (Point Placement sqDist)
open Blade.Joint (Corner)
open SaddleMount.ExplicitNormal
open SaddleMount.EffectivePlane (lift)
open Development Development.Reader
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

def page (q : Corner → V) (n : V) (t : Twist) : Page :=
  ⟨q (t .apex),q (t .lo),q (t .hi),n⟩

variable {ι α : Type} {P : Growth.Patch ι α} (D : Diagram P)
    (q : ι → Corner → V) (n : ι → V)

def block (i : ι) : Matrix3 :=
  let j := Diagram.base P.toRooted i
  transition (D.upper i) (D.lower i) (page (q j) (n j) (D.upper i)) (page (q i) (n i) (D.lower i))

def path (i : ι) := (climb P.toRooted i).map (block D q n)

variable {D} {p : α → Point} {f : ι → Face} (r : Reader.Rows D p f)
    (U : Placement)

def flatview (i : ι) :=
  view (Attach.compose U (r.linkage.placed r.linkage.goal r.linkage.finish i)) (f i)

def AlignedPages (q : ι → Corner → V) (n : ι → V) (f : ι → Face) :=
  ∀ i t, (page (q i) (n i) t).Reads (sort t (f i))

theorem transfer (a : AlignedPages q n f) (i : ι) (h : i ≠ P.root) (x : V) :
    expand (flatview r U (P.parent i)) (applyM x (block D q n i)) =
      expand (flatview r U i) x := by
  let j := Diagram.base P.toRooted i
  let A := Attach.compose U (r.linkage.placed r.linkage.goal r.linkage.finish (P.parent i))
  have u := matrix_correct (f j) (f i) (D.upper i) (D.lower i)
    (r.linkage.joints i) (a j _) (a i _) A x
  have v : view A (f j) = flatview r U (P.parent i) := by
    rw [show j = P.parent i by exact ite_eq_right h]
    rfl
  rw [v] at u
  refine u.trans ?_
  rw [flatview,Linkage.parent _ _ h]
  rfl

theorem induction_path (a : AlignedPages q n f) (i : ι) (x : V) :
    expand (view U (f P.root)) ((path D q n i).foldl applyM x) =
      expand (flatview r U i) x := by
  by_cases h : i = P.root
  · rw [h,path,climb,ite_eq_left rfl,List.map_nil,List.foldl_nil,flatview,Linkage.root]
    rfl
  have g : path D q n i = block D q n i :: path D q n (P.parent i) := by
    rw [path,climb,ite_eq_right h,List.map_cons]
    rfl
  rw [g,List.foldl_cons]
  exact (induction_path a (P.parent i) _).trans (transfer q n r U a i h x)
termination_by P.rank i
decreasing_by exact P.drops i h

def write (q : ι → Corner → V) (n : ι → V) (D : Diagram P)
    (root : Corner → V) (i : ι) (c : Corner) :=
  applyM ((path D q n i).foldl applyM (basis c)) (tuple root)

theorem development (a : AlignedPages q n f)
    {root : Corner → V} (m : ∀ c : Corner, lift (root c) = U.f (c.get (f P.root)))
    (i : ι) (c : Corner) :
    lift (write q n D root i c) = U.f (c.get (Address.terminal r.linkage f i)) := by
  have h : lift ∘ root = view U (f P.root) := funext m
  rw [write,lift_apply,h,induction_path q n r U a,expands,Address.terminal,c.placed]
  rfl

#print axioms development
end TriangleTree.Book.Jacket.Repaired.Transfer
end

