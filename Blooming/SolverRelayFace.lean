import SolverRelayCriterion
import SolverTriangularTrace

namespace Bridge.Workspace.Relay
open FiniteDrawing.FiniteZero Thom Sweep Set
open SectionTerms (locus onVector)
open Triangular
open Triangular.BoxCut (face projectTo)
open Param.Address
noncomputable section

variable {X : Type} {D : Data X}

abbrev Books (D : Data X) := ∀ x, Menu.Book (D.n x)

def prior (b : Task D) := projectTo b.le b.z
def region (b : Task D) := face (surface b.query) b.le (prior b)

structure Good (m : Books D) (b : Task D) : Prop where
  running : b.stop = false
  left : Menu.Trace (m b.x) b.z
  right : Menu.Trace (m b.x) b.w
  connected : b.w ∈ connectedComponentIn (region b) b.z

variable {m : Books D} {b : Task D}

theorem Good.last (h : Good m b) (e : b.k = D.n b.x) : b.z = b.w := by
  have t : b.w ∈ region b := connectedComponentIn_subset _ _ h.connected
  funext i
  exact (congrFun t.2 (⟨i.val,i.isLt.trans_le e.ge⟩ : Fin b.k)).symm

theorem Good.initial (run : b.stop = false) (k : b.k = 0)
    (l : Menu.Trace (m b.x) b.z) (r : Menu.Trace (m b.x) b.w) (p : b.query.path) :
    Good m b := by
  have sub : surface b.query ⊆ region b := by
    intro z hz
    refine ⟨hz,?_⟩
    funext i
    have lt := i.isLt
    omega
  have mem : b.w ∈ connectedComponentIn (surface b.query) b.z := by
    change b.w ∈ connectedComponentIn (locus (D.n b.x) (D.P b.x)) b.z
    rw [connectedComponentIn_eq_image b.start]
    exact ⟨_,pathComponent_subset_component _ p.joined_subtype,rfl⟩
  exact ⟨run,l,r,connectedComponentIn_mono _ sub mem⟩

def index (a : Live D) : Fin (D.n a.val.x) := ⟨a.val.k,Task.lt a.property⟩

def height (a : Live D) (x : SpaceAt a) := x (index a)

theorem height_eq (a : Live D) : altitude a.val.query = height a :=
  BoxCut.coordinate (index a)

theorem next_subset (a : Live D) {x : SpaceAt a} {v : ℝ}
    (hx : x ∈ fiber (region a.val) (height a) v) :
    fiber (region a.val) (height a) v ⊆
    face (surface a.val.query) (show a.val.k+1 ≤ D.n a.val.x from Task.lt a.property)
      (projectTo (show a.val.k+1 ≤ D.n a.val.x from Task.lt a.property) x) := by
  intro y hy
  refine ⟨hy.1.1,?_⟩
  funext i
  have lt : i.val < a.val.k + 1 := i.isLt
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq|less
  · have id : (⟨i.val,i.isLt.trans_le (Task.lt a.property)⟩ : Fin (D.n a.val.x)) = index a :=
      Fin.ext eq
    exact (congrArg y id).trans ((hy.2.trans hx.2.symm).trans (congrArg x id.symm))
  · exact congrFun (hy.1.2.trans hx.1.2.symm) ⟨i.val,less⟩

theorem enter (a : Live D) (cap : Menu.Captures (m a.val.x) (D.p a.val.x))
    {x y : SpaceAt a} (l : Menu.Trace (m a.val.x) x) (r : Menu.Trace (m a.val.x) y)
    {v : ℝ} (hx : x ∈ fiber (region a.val) (height a) v)
    (join : y ∈ connectedComponentIn (fiber (region a.val) (height a) v) x) :
    passage (Good m) a x y := by
  have hy := connectedComponentIn_subset _ _ join
  exact ⟨hx.1.1,hy.1.1,cap.trace l,cap.trace r,rfl,l,r,
    connectedComponentIn_mono _ (next_subset a hx) join⟩

#print axioms Good.initial
#print axioms enter
end
end Bridge.Workspace.Relay
