import GateGeoPolar
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word}

open Set
variable {k : ℕ}

theorem Row.zero (s : X → Word) (k : ℕ) : Row s (fun _ => (0:Env k)) := fun _ => RealQ.zero _

theorem Row.ray {f : X → ℝ} {v : X → Env k} (a : RealQ s f) (b : Row s v) :
    Row s (fun x => Gate.ray (f x) (v x)) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [Gate.ray] using a
  · simpa [Gate.ray] using b i

theorem Row.down {v : X → Env (k+1)} (a : Row s v) :
    Row s (fun x => Gate.down (v x)) := fun j => a _

theorem Row.reduce {v w : X → Env (k+1)} (a : Row s v) (b : Row s w) :
    Row s (fun x => Gate.reduce (v x) (w x)) :=
  fun j => (a 0).mul (((a 0).mul (b j.succ)).sub ((a j.succ).mul (b 0)))

theorem Row.recover {v : X → Env (k+1)} {w : X → Env k} (a : Row s v) (b : Row s w) :
    Row s (fun x => Gate.recover (v x) (w x)) :=
  Row.ray ((a 0).mul (a.down.dot b)).neg (fun j => ((a 0).pow 2).mul (b j))

variable {A : X → Set (Env k)} {p : X → Env k}

theorem Rows.cone (a : Rows s A) (b : Row s p) : Can s (fun x => Gate.cone (A x) (p x)) :=
  a.all (fun x v => 0 ≤ Compile.dot v (p x))
    (fun _ u _ h _ => (RealQ.zero _).le (h.dot (b.lift u)))

theorem Rows.single (b : Row s p) : Rows s (fun x => {p x}) :=
  Scan.singleton (fun _ u => b.lift u)

theorem Rows.pick (a : Rows s A) (b : Row s p) : Rows s (fun x => Gate.pick (A x) (p x)) :=
  (Rows.single b).restrict (fun x v => Gate.cone (A x) v)
    (fun _ u _ h => Rows.cone (a.lift u) h) (fun _ u h => h.lift u)

theorem Rows.polar (a : Rows s A) : Rows s (fun x => Gate.polar k (A x)) := by
  induction k generalizing X with
  | zero =>
    exact ⟨fun _ => finite_empty,fun _ _ _ _ => (Can.fixed _ True).change fun _ => by simp [Gate.polar]⟩
  | succ k ih =>
    simp only [Gate.polar]
    have pos := a.pick (Row.ray (RealQ.one s) (Row.zero s k))
    have neg := a.pick (Row.ray (RealQ.one s).neg (Row.zero s k))
    have tail := ih (a.image (K:=Row) (fun _ => down) (fun _ _ _ h => h.down))
    have b := tail.image (K:=Row) (fun _ => ray 0) (fun _ _ _ h => Row.ray (RealQ.zero _) h)
    apply Scan.union ((pos.union neg).union b)
    have l := a.restrict (fun _ u => u 0 ≠ 0)
      (fun _ _ _ h => ((h 0).eq (RealQ.zero _)).no) (fun _ u h => h.lift u)
    refine l.bind (fun x v => recover v '' Gate.polar k (reduce v '' A x)) ?_
      (fun x _ _ => (polar_finite _ ((a.finite x).image _)).image _)
    intro Y t f z v p
    have r := (a.lift z).image (K:=Row) (fun x => reduce (v x))
      (fun _ u _ h => (p.lift u).reduce h)
    exact (ih r).image (K:=Row) (fun x => recover (v x)) (fun _ u _ h => (p.lift u).recover h)

theorem Rows.fail (a : Rows s A) (b : Row s p) :
    Can s (fun x => Gate.fail (A x) (p x)) :=
  (a.polar.some (fun x w => Compile.dot (p x) w < 0)
    (fun _ u _ h _ => ((b.lift u).dot h).lt (RealQ.zero _))).change
    (fun x => (exists_ray _ (a.finite x) _).symm)

#print axioms Rows.polar
#print axioms Rows.fail
end ContinuousBlooming.Drawings.Integer.Gate
end
