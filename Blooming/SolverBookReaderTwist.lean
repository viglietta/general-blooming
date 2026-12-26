import SolverBookDevelopMesh
import SolverTreeNet

noncomputable section
namespace TriangleTree.Book.Development
open Growth (Rooted Patch)
open FreeNet (Spin turnAt)
open SaddleKin (point coords V)
open SaddleShell (Placement Point)
open Blade.Joint (chain chain_eq shadow shadow_eq rotation chain_cont ContinuousAtPoints)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι α : Type} {T : Rooted ι} {P : Patch ι α} {i j : ι}

open Blade.Joint (Corner)
open FanSample.Deck (vertices)
open Set (range)
namespace Reader

abbrev Twist := Corner ≃ Corner
def sort (p : Twist) (f : Face) : Face :=
  ⟨(p .apex).get f,(p .lo).get f,(p .hi).get f⟩

theorem get_sort (p : Twist) (c : Corner) (f : Face) :
    c.get (sort p f) = (p c).get f := by cases c <;> rfl

theorem sorted_vertices (p : Twist) (f : Face) : vertices (sort p f) = vertices f := by
  have a (g : Face) : vertices g = range (fun c : Corner => c.get g) := by
    ext x
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨.apex,rfl⟩
      · exact ⟨.lo,rfl⟩
      exact ⟨.hi,rfl⟩
    rintro ⟨(_|_|_),rfl⟩ <;> simp [vertices,Corner.get]
  simp only [a,get_sort]
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨p i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨p.symm i,by simp⟩

open Spine (wedge ip edge radial area size)

private def normal (f : Face) := wedge (edge f) (radial f)

private theorem sign (p : Twist) (f : Face) :
    normal (sort p f) = normal f ∨ normal (sort p f) = -normal f := by
  have a : p .apex ≠ p .lo := p.injective.ne (by intro e; cases e)
  have b : p .apex ≠ p .hi := p.injective.ne (by intro e; cases e)
  have c : p .lo ≠ p .hi := p.injective.ne (by intro e; cases e)
  unfold sort
  generalize p .apex = i, p .lo = j, p .hi = k at *
  cases i <;> cases j <;> cases k <;> try contradiction
  all_goals
    first
    | solve | left; ext <;> simp [normal,edge,radial,Corner.get,wedge] <;> ring
    | solve | right; ext <;> simp [normal,edge,radial,Corner.get,wedge] <;> ring

theorem sorted_size (p : Twist) (f : Face) : size (sort p f) = size f := by
  change Spine.sq (normal _) = Spine.sq (normal f)
  rcases sign p f with e|e <;> rw [e]
  simp [Spine.sq,ip]

theorem with_ends {c d : Corner} (h : c ≠ d) :
    ∃ p : Twist, p .lo = c ∧ p .hi = d := by
  let u := Equiv.swap Corner.lo c
  let v := Equiv.swap (u .hi) d
  have a : u .lo = c := Equiv.swap_apply_left _ _
  have b : c ≠ u .hi := by
    rw [← a]
    exact u.injective.ne (by intro z; cases z)
  refine ⟨u.trans v,?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,a]
  exact Equiv.swap_apply_of_ne_of_ne b h

abbrev Matrix := Corner × Corner → Bool

def aligned (m : Matrix) (t : Twist × Twist) : Prop :=
  m (t.1 .lo,t.2 .lo) = true ∧ m (t.1 .hi,t.2 .hi) = true

def order (m : Matrix) : Twist × Twist :=
  if h : ∃ t, aligned m t then h.choose else ⟨Equiv.refl _,Equiv.refl _⟩

def grid (u v : Corner → α) : Matrix := fun p => decide (u p.1 = v p.2)

theorem order_spec (u v : Corner → α) (a : Growth.edge (range u) (range v)) :
    let t := order (grid u v)
    u (t.1 .lo) = v (t.2 .lo) ∧ u (t.1 .hi) = v (t.2 .hi) := by
  obtain ⟨x,y,h,⟨⟨c,e⟩,⟨d,f⟩⟩,⟨⟨i,g⟩,⟨j,k⟩⟩⟩ := a
  obtain ⟨p,b,w⟩ := with_ends (c:=c) (d:=i) (by rintro rfl; exact h (e.symm.trans g))
  obtain ⟨q,l,t⟩ := with_ends (c:=d) (d:=j) (by rintro rfl; exact h (f.symm.trans k))
  have r : ∃ s, aligned (grid u v) s :=
    ⟨(p,q),by simp [aligned,grid,b,w,l,t,e,g,f,k]⟩
  have z : aligned (grid u v) (order (grid u v)) := by
    rw [order,dite_eq_left r]
    exact r.choose_spec
  simpa only [aligned,grid,decide_eq_true_eq] using z

#print axioms order_spec
#print axioms sorted_size
end Reader
end TriangleTree.Book.Development
