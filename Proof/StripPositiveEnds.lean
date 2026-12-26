import StripPositiveContour

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale wire sourceRadius)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane residual)
open SaddleMount.Strip (world world_front)
open SaddleMount.ExplicitNormal (dot)
open SaddleShell (Point Placement)
open SaddleShell.DividerMotion (Original Initial Joint)
open SaddleKin (V Frame)
open Socket (oldDock oldFrame oldAngle incline stand_unit supportAngle stand_angle
  centerBits center_fit dock_bound hubSide hubPin HingeAt DockAt)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j : ℕ} {ε M : ℝ}
open SaddleMount.EffectivePlane (lift det meet err)
open SaddleMount.Strip (Weld placement parameter fresh value)
variable {d e : ℕ} {a b : Plane} {s : Fin d → Plane} {t : Fin e → Plane}

def jointTip (k : Fin d) (r : Bool) := if r then step k else k
def adjacentSide (k : Fin d) (r : Bool) := if r then step k else back k

def Welds (a b : Plane) (s : Fin d → Plane) (t : Fin e → Plane) (k : Fin d) (l : Fin e) :=
  ∃ twist : Bool, ∀ r : Bool, Weld a b (s (adjacentSide k r)) (t (adjacentSide l (r ^^ twist)))

namespace Contour
variable (C : Contour a s) (D : Contour b t)

def atTip (a : Plane) (s : Fin d → Plane) (k : Fin d) (r : Bool) :=
  lift (triplePoint a s (jointTip k r))

include C in
theorem tip_hit (k : Fin d) (r : Bool) :
    let p := atTip a s k r
    residual a p = 0 ∧ residual (s k) p = 0 ∧ residual (s (adjacentSide k r)) p = 0 := by
  cases r
  · exact ⟨(C.hit k).1,(C.hit k).2.2,(C.hit k).2.1⟩
  exact ⟨(C.hit _).1,C.last k,(C.hit _).2.2⟩

include C D in
theorem welded {k : Fin d} {l : Fin e} {r p : Bool}
    (x : s k = b) (y : t l = a)
    (w : Weld a b (s (adjacentSide k r)) (t (adjacentSide l p))) :
    atTip a s k r = atTip b t l p := by
  obtain ⟨u,v,z⟩ := C.tip_hit k r
  obtain ⟨i,j,h⟩ := D.tip_hit l p
  rw [x] at v
  rw [y] at j
  exact (SaddleMount.EffectivePlane.unique_meet w.first u v z).trans
    ((congrArg lift w.front.symm).trans (SaddleMount.EffectivePlane.unique_meet w.second j i h).symm)

include C D in
theorem pair {k : Fin d} {l : Fin e} (x : s k = b) (y : t l = a) (w : Welds a b s t k l) :
    let p := C.cycle.spatial (placement C.unit)
    let q := D.cycle.spatial (placement D.unit)
    (p k = q l ∧ p (step k) = q (step l)) ∨ (p k = q (step l) ∧ p (step k) = q l) := by
  simp only [C.at_vertex,D.at_vertex]
  obtain ⟨twist,h⟩ := w
  have f := C.welded D x y (h false)
  have g := C.welded D x y (h true)
  cases twist
  · exact .inl ⟨f,g⟩
  exact .inr ⟨f,g⟩

include C in
theorem tip_separate (k : Fin d) (r : Bool) :
    residual (s (adjacentSide k r)) (atTip a s k (!r)) < 0 := by
  cases r
  · exact C.inside _ _ (turn_ne C.count k) (by
      change back k ≠ back (step k)
      rw [back_step]
      exact fun g => step_ne C.count k ((congrArg step g.symm).trans (step_back _)))
  exact C.inside _ _ (step_ne C.count k) (turn_ne C.count k).symm

include C in
theorem tip_index {k l : Fin d} {X : Point}
    (h : Touch k l)
    (u : C.cycle.EndAt (placement C.unit) k X)
    (v : C.cycle.EndAt (placement C.unit) l X) :
    ∃ r, l = adjacentSide k r ∧ X = atTip a s k r := by
  have z : residual (s l) X = 0 := by
    rcases v with v|v
    · rw [←v,C.at_vertex]
      exact (C.hit _).2.2
    rw [←v,C.at_vertex]
    exact C.last l
  obtain ⟨r,e⟩ : ∃ r, l = adjacentSide k r := by
    rcases h with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨w,g⟩ : ∃ r, X = atTip a s k r := by
    rcases u with u|u
    · exact ⟨false,u.symm.trans (C.at_vertex _)⟩
    exact ⟨true,u.symm.trans (C.at_vertex _)⟩
  by_cases b : w = r
  · exact ⟨r,e,b ▸ g⟩
  have c : w = !r := by cases w <;> cases r <;> simp_all
  rw [g,e,c] at z
  exact ((C.tip_separate k r).ne z).elim

include C in
theorem tip_injective (k : Fin d) : Function.Injective (atTip a s k) := by
  intro x y h
  by_contra e
  have t : y = !x := by cases x <;> cases y <;> simp_all
  have q := (C.tip_hit k x).2.2
  rw [h,t] at q
  exact (C.tip_separate k x).ne q

include C D in
theorem crossing {k v : Fin d} {l w : Fin e} {X : Point}
    (x : s k = b) (y : t l = a) (f : Welds a b s t k l)
    (h : Touch k v) (g : Touch l w)
    (a₀ : C.cycle.EndAt (placement C.unit) k X)
    (a₁ : C.cycle.EndAt (placement C.unit) v X)
    (b₀ : D.cycle.EndAt (placement D.unit) l X)
    (b₁ : D.cycle.EndAt (placement D.unit) w X) :
    Weld a b (s v) (t w) := by
  obtain ⟨r,rfl,u⟩ := C.tip_index h a₀ a₁
  obtain ⟨z,rfl,p⟩ := D.tip_index g b₀ b₁
  obtain ⟨twist,e⟩ := f
  have q : z = (r ^^ twist) := D.tip_injective l (p.symm.trans (u.trans (C.welded D x y (e r))))
  rw [q]
  exact e r

#print axioms crossing
#print axioms pair
end Contour
end PairedInteger.Strip.Topology
end
