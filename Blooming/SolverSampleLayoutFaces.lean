import SolverSampleLayoutPairs

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

variable (u : ℕ → Pt)

def face : Tile d n → Face
  | .cap i _ _ => match d with
      | .left => ⟨u 0,u i,u (i+1)⟩
      | .right => ⟨u 0,u (i+1),u i⟩
  | .wing j => Strip.triangle (fun k => u (rep d n k)) j
  | .bar i => ⟨u (rep d n (i.val+1)),u (2*i.val),u (2*i.val+1)⟩
  | .lip _ => ⟨u (2*n),u (2*n-1),u (2*n+1)⟩

theorem labels (x : Tile d n) :
    vertices (face u x) = {u (indices x).a,u (indices x).b,u (indices x).c} := by
  cases x <;> cases d <;> ext <;>
    simp only [vertices,indices,face,Strip.triangle,Set.mem_insert_iff,Set.mem_singleton_iff] <;>
    tauto

def spine (d : Side) (n : ℕ) : Tile d n :=
  .cap (upper d n) le_rfl ((limits d n).2.trans (Nat.le_succ _))

def level (d : Side) (j : Fin n) : Tile d n :=
  if h : j.val = 0 then spine d n else .wing ⟨j.val-1,by omega⟩

theorem survives (d : Side) (j : Fin n) :
    face u (level d j) =
    Strip.level (face u (spine d n)) (fun i => u (rep d n i)) j := by
  unfold level Strip.level
  split <;> rfl

theorem corners (d : Side) (h : 0 < n) :
    (face u (spine d n)).apex = u (rep d n 0) ∧
    ∃ c : Blade.Joint.Corner, c.get (face u (spine d n)) = u (rep d n n) := by
  rw [first d h,last]
  cases d with
  | left => exact ⟨rfl,.lo,rfl⟩
  | right => exact ⟨rfl,.hi,rfl⟩

theorem carries {j : Fin n} {k : ℕ} (g : Strip.carries j k) (d : Side) :
    ∃ c : Blade.Joint.Corner, c.get (face u (level d j)) = u (rep d n k) := by
  rw [survives]
  have a := corners u d (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  exact Strip.at_level a.1 a.2 g

def corner (n : ℕ) : Fin (2*n+4) → Pt := fun i => u i

variable (h : 0 < n)
include h

theorem arc {x y : Tile d n} (e : Outside (indices x) (indices y)) :
    Arc (corner u n) (vertices (face u x)) (vertices (face u y)) := by
  rw [labels,labels]
  obtain ⟨a,b,c⟩ := valid h x
  obtain ⟨p,q,r⟩ := valid h y
  refine ⟨⟨_,(p.trans q).trans r⟩,⟨_,r⟩,p.trans q,
    Set.mem_insert _ _,.inr (.inr rfl),?_,?_⟩
  · intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨⟨_,(a.trans b).trans c⟩,rfl,e.1⟩
    · exact ⟨⟨_,b.trans c⟩,rfl,e.2.1⟩
    exact ⟨⟨_,c⟩,rfl,e.2.2⟩
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨⟨_,(p.trans q).trans r⟩,rfl,le_rfl,(p.trans q).le⟩
  · exact ⟨⟨_,q.trans r⟩,rfl,p.le,q.le⟩
  exact ⟨⟨_,r⟩,rfl,(p.trans q).le,le_rfl⟩

#print axioms carries
#print axioms arc
end Layout
end TriangleTree.Book.Clear.Order
