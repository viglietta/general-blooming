import SolverFanPlanDisplay
import SolverWingBudget

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point Placement)
open SaddleKin (V coords)
open Crossing (transport Faithful)
open Crossing.Budget
open Error (Close)
set_option maxHeartbeats 360000
set_option maxRecDepth 4096

variable {ι : Type} {a b A B : ι → Face} {r ε : ℝ}
    {e f : Entry a} {p : Point} {d o : V} {z : FreeNet.Spin}

def Entry.adjust (e : Entry a) (A : ι → Face) : Entry A where
  label := e.label
  start := e.start
  model := unplace e.start (A e.label)
  home := by simp only [transport,unplace,source_spec]

theorem Entry.unchanged (h : A e.label = a e.label) : (e.adjust A).model = e.model := by
  change unplace e.start (A e.label) = _
  rw [h,← e.home,unplace_transport]

structure Shift (a b A B : ι → Face) (r : ℝ) : Prop where
  close : ∀ i, Faithful (r^100) (a i) (A i)
  retains : ∀ i j (c k : Corner),
    c.get (a i) = k.get (a j) → c.get (b i) = k.get (b j) →
    c.get (A i) = k.get (A j) ∧ c.get (B i) = k.get (B j)

namespace Shift
variable (s : Shift a b A B r)
include s

theorem local_close (e : Entry a) : Faithful (r^100) e.model (e.adjust A).model := by
  intro c
  have h := (s.close e.label c).pushed (inverse e.start)
  rw [← e.home,Corner.placed] at h
  change Close (source e.start (c.get (A e.label)) -
    source e.start (e.start.f (c.get e.model))) _ at h
  rw [source_cancel] at h
  cases c <;> exact h

theorem corners (k : CloseShared b e f p ε) :
    CloseShared B (e.adjust A) (f.adjust A) p (r^100+ε) := by
  obtain ⟨c,j,x,y,g,w⟩ := k
  obtain ⟨u,v⟩ := s.retains _ _ _ _ g w
  exact ⟨c,j,(s.local_close e c).step x,(s.local_close f j).step y,u,v⟩

theorem face {q : Face} (v : Faithful ε q e.model) :
    Faithful (r^100+ε) q (e.adjust A).model :=
  fun c => (s.local_close e c).step (v c)

#print axioms corners
end Shift
end TriangleTree.Blade.Joint
