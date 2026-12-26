import TerminalPrecision
import StripShellTime

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane Strip Terminal
open FiniteDrawing.Compile.Serial (Computes)

variable {X : Type} {s : X → Word} {n : X → ℕ} {a b c : X → Plane}
  {l g r q : X → ℚ}

theorem Q.ceilRoot (h : Q s q) (k : Tally s n) :
    Q s (fun i => ceiling (q i) (n i)) := by
  have t := (Q.const s 1).add h
  exact t.mul (((h.div (t.mul t)).bisect k).add ((Q.const s 1).div k.binaryPower))

theorem Q.normTurn (u : Q s l) (v : Q s g) (w : Q s r) :
    Q s (fun i => normSq (l i) (g i) (r i)) :=
  ((Q.const s 1).sub (((Q.const s 2).mul u).mul v)).add ((u.pow 2).mul w)

theorem Q.turnMargin (u : Q s l) (v : Q s g) (w : Q s r) :
    Q s (fun i => margin (l i) (g i) (r i)) :=
  (u.normTurn v w).sub (((Q.const s 1).sub (u.mul v)).pow 2)

theorem Q.turnLoss (u : Q s l) (v : Q s g) (w : Q s r) :
    Q s (fun i => loss (l i) (g i) (r i)) :=
  (((Q.const s 6).mul u).mul (((Q.const s 1).add (u.normTurn v w)).pow 3)).div (u.turnMargin v w)

theorem PlaneQ.turn (p : PlaneQ s a) (t : PlaneQ s b) (e : PlaneQ s c)
    (u : Q s l) (k : Tally s n) :
    PlaneQ s (fun i => bend (a i) (b i) (c i) (l i) (n i)) := by
  have d := p.normal.sub t.normal
  have v := e.normal.dot d
  have w := d.dot d
  have j := k.add (Tally.length (u.turnLoss v w))
  have y := (Q.const s 1).add ((u.normTurn v w).ceilRoot j)
  have z := y.sub (u.mul v)
  have m := (z.pow 2).add (u.turnMargin v w)
  have den := (y.pow 2).sub ((u.pow 2).mul w)
  have f := den.div m
  have o := (((Q.const s 2).mul u).mul z).div den
  exact PlaneQ.mk ((e.normal.sub (d.smul o)).smul f)
    (f.mul (e.height.sub (o.mul (p.height.sub t.height))))

def turnInput (x : (Plane × Plane) × Plane × ℚ × ℕ) :=
  pairWords (pairWords (planeCode x.1.1) (planeCode x.1.2))
    (pairWords (planeCode x.2.1) (pairWords (qcode x.2.2.1) (Bridge.Emit.ones x.2.2.2)))

theorem terminal_program :
    ∃ u : Word → Word, PolyTime u ∧ ∀ (a b c : Plane) (l : ℚ) (k : ℕ),
      u (turnInput ((a,b),c,l,k)) = planeCode (bend a b c l k) := by
  have p : PlaneQ turnInput (fun y => y.1.1) := (Computes.source turnInput).fst.fst
  have t : PlaneQ turnInput (fun y => y.1.2) := (Computes.source turnInput).fst.snd
  have e : PlaneQ turnInput (fun y => y.2.1) := (Computes.source turnInput).snd.fst
  have r : Q turnInput (fun y => y.2.2.1) := (Computes.source turnInput).snd.snd.fst
  have j : Tally turnInput (fun y => y.2.2.2) := (Computes.source turnInput).snd.snd.snd
  obtain ⟨u,h,z⟩ := p.turn t e r j
  exact ⟨u,h,fun a b c l k => z ((a,b),c,l,k)⟩

#print axioms terminal_program
end PairedInteger
