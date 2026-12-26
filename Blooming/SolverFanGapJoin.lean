import SolverFanGapCell
import SolverFanGapWeights
import SolverFanGapPull

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Quilt
open FanSample.Deck (LinearTest)
open Casing (depth endpoint node pairIDs)
open Fill (Mesh index)
open TriangleTree.Blade.Joint (Corner)
variable {n : ℕ} {μ : ℝ} {ι : Type}
    {M : Profile n μ} {x : Point} {S T : Set (Pin n)}
    {b : Bool} {i j : Fin (n+1)}

private theorem two_sides {a b c d x y : Fin (n+1)}
    (h : a ≠ c) (e : b ≠ d) (j : a = d → b ≠ c)
    (k : x = a ∨ x = b) (l : x = c ∨ x = d)
    (u : y = a ∨ y = b) (v : y = c ∨ y = d) : y = x := by
  grind

theorem meets_edge {u z : ℝ} {f : Fin (n+1) → Prop} {D : Mesh ι n}
    (h : lies D f S) (k : ¬ f i) (a : Packet (point M) (M.A.edge i u z) S)
    (hu : u ∈ UnitRange) (hz : z ∈ UnitRange)
    {w : Bool} (v : hits u w) (r : hits z b) : (b,endpoint i w) ∈ S := by
  obtain ⟨p,l,e⟩ := a.has_column hu hz v
  obtain ⟨q,m,d⟩ := a.has_row r
  rcases h with ⟨g,j,h⟩|⟨j,y,t,h⟩
  · have c := sheet_cap h
    have z : p = (b,endpoint i w) :=
      Prod.ext ((c p l).trans ((c q m).symm.trans d)) e
    rwa [← z]
  have ne : i ≠ j := by rintro rfl; contradiction
  have n : i+1 ≠ j+1 := fun v => ne (add_right_cancel v)
  have no : i = j+1 → i+1 ≠ j := by
    intro v
    have g := M.A.distinct i
    rw [M.left,M.right,v,add_sub_cancel_right] at g
    rw [v]
    exact g.symm
  have z : q.2 = p.2 := by
    have u := a.goes hu hz p l
    have t := a.goes hu hz q m
    have c := half_on h p l
    have d := half_on h q m
    exact two_sides ne n no u c t d
  have t : q = (b,endpoint i w) := Prod.ext d (z.trans e)
  rwa [← t]

def tag {α : Type} (f : Fin (n+1) → α) (w : Pin n) := (w.1,f w.2)

theorem tag_inj {α : Type} {f : Fin (n+1) → α} (v : Function.Injective f) :
    Function.Injective (tag f) :=
  fun _ _ h => Prod.ext (congrArg (@Prod.fst Bool α) h) (v (congrArg (@Prod.snd Bool α) h))

theorem block_inj (M : Profile n μ) : Function.Injective (Block.physical M) :=
  fun _ _ h => Panel.same_place M.positive (M.E.injective h)

variable {α : Type} {f : Fin (n+1) → α} {D : Mesh ι n}
    {g : Fin (n+1) → Prop} {R U : Set (Bool × α)} {y : Point}

def Local (M : Profile n μ) (f : Fin (n+1) → α) (D : Mesh ι n)
    (g : Fin (n+1) → Prop) (y : Point) (R : Set (Bool × α)) : Prop :=
  ∃ x S, Block.physical M x = y ∧ Packet (point M) x S ∧ lies D g S ∧ tag f '' S = R

theorem localize {p : Bool × α → Point} (a : Packet p y R) (i : Function.Injective f)
    (m : ∀ w, p (tag f w) = Block.physical M (point M w))
    (h : lies D g S) (r : R ⊆ tag f '' S) : Local M f D g y R := by
  obtain ⟨T,l,t,u⟩ := a.lift (tag_inj i) r
  have b : Packet (Block.physical M ∘ point M) y T := u.same (fun w _ => m w)
  obtain ⟨x,v,c⟩ := Packet.affine (Block.physical_blend M) b
  refine ⟨x,T,v,c,?_,t⟩
  rcases h with ⟨b,j,e⟩|⟨j,h,k,e⟩
  · exact .inl ⟨b,j,l.trans e⟩
  exact .inr ⟨j,h,k,l.trans e⟩

namespace Local
theorem belongs (h : Local M f D g y R) : y ∈ Block.solid M := by
  obtain ⟨x,S,rfl,a,_,_⟩ := h
  refine ⟨x,?_,rfl⟩
  exact convexHull_min (by rintro _ ⟨i,_,rfl⟩; exact satisfies M i)
    (cell_convex M.K) a.at_hull

theorem internal (o : D.orderedSides) (h : Local M f D g y R)
    (k : Local M f D g y U) : Share R U := by
  obtain ⟨x,S,rfl,a,u,rfl⟩ := h
  obtain ⟨w,T,e,c,v,rfl⟩ := k
  have h := block_inj M e
  subst w
  obtain ⟨p,l,q⟩ := a.local_share c o u v
  exact ⟨_,mem_image_of_mem _ l,mem_image_of_mem _ q⟩

#print axioms internal
end Local
end Quilt
end TriangleTree.Book.Jacket
