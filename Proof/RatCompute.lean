import RatComputeCore

namespace PairedInteger
open Complexity ConvexUnfolding FiniteDrawing.Compile.Serial
open SectionF.SignedRationalField

abbrev Q {X : Type} (s : X → Word) (a : X → ℚ) :=
  Computes s (fun x => qcode (a x))

abbrev VecQ {X : Type} (s : X → Word) (a : X → ExplicitFile.Triple) :=
  Computes s (fun x => vcode (a x))

abbrev EntryQ {X : Type} (s : X → Word) (a : X → ExplicitFile.Entry) :=
  Computes s (fun x => ecode (a x))

variable {X : Type} {s : X → Word} {a b c : X → ℚ}
  {u v : X → ExplicitFile.Triple} {t : X → ExplicitFile.Entry}

namespace Q

theorem const (s : X → Word) (q : ℚ) : Q s (fun _ => q) :=
  Computes.const s (qcode q)

theorem add (f : Q s a) (g : Q s b) : Q s (fun x => a x + b x) :=
  (((f.pair g).map ratAdd_polyTime).map Rational.finish_poly).change
    (fun _ => Rational.add _ _)

theorem sub (f : Q s a) (g : Q s b) : Q s (fun x => a x - b x) :=
  (((f.pair g).map ratSub_polyTime).map Rational.finish_poly).change
    (fun _ => Rational.sub _ _)

theorem mul (f : Q s a) (g : Q s b) : Q s (fun x => a x * b x) :=
  (((f.pair g).map ratMul_polyTime).map Rational.finish_poly).change
    (fun _ => Rational.mul _ _)

theorem div (f : Q s a) (g : Q s b) : Q s (fun x => a x / b x) :=
  (((f.pair g).map ratDiv_polyTime).map Rational.finish_poly).change
    (fun _ => Rational.div _ _)

theorem neg (f : Q s a) : Q s (fun x => -a x) :=
  ((f.map ratNeg_polyTime).map Rational.finish_poly).change
    (fun _ => Rational.neg _)

theorem inv (f : Q s a) : Q s (fun x => (a x)⁻¹) :=
  ((f.map ratInv_polyTime).map Rational.finish_poly).change
    (fun _ => Rational.inv _)

theorem pow (f : Q s a) (n : ℕ) : Q s (fun x => (a x)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using const s 1
  | succ n h => simpa only [pow_succ] using h.mul f

theorem lt (f : Q s a) (g : Q s b) : Computes s (fun x => [decide (a x < b x)]) :=
  ((f.pair g).map SectionE.SignedRationalComparison.comparisonWord_polyTime).change
    (fun _ => Rational.less _ _)

theorem le (f : Q s a) (g : Q s b) : Computes s (fun x => [decide (a x ≤ b x)]) := by
  apply ((g.lt f).map (Bridge.GateInit.map_poly Bool.not polyTime_id)).change
  intro x
  by_cases e : b x < a x
  · simp [e,not_le.mpr e]
  · simp [e,le_of_not_gt e]

theorem eq (f : Q s a) (g : Q s b) : Computes s (fun x => [decide (a x = b x)]) := by
  apply ((f.le g).combine (g.le f) (fun u v => [u.headD false && v.headD false])
    (fun h k => Bridge.GateInit.bool_poly (· && ·) h k)).change
  intro x
  simp [le_antisymm_iff]

theorem ite {P : X → Prop} [d : DecidablePred P]
    (h : Computes s (fun x => [decide (P x)])) (f : Q s a) (g : Q s b) :
    Q s (fun x => if P x then a x else b x) := by
  apply (h.choose f g).change
  intro x
  simp only [List.headD_cons,decide_eq_true_eq,apply_ite qcode]

theorem abs (f : Q s a) : Q s (fun x => |a x|) := by
  apply (ite (f.lt (const s 0)) f.neg f).change
  intro x
  by_cases h : a x < 0
  · simp [h,abs_of_neg h]
  · simp [h,abs_of_nonneg (le_of_not_gt h)]

theorem nat {n : X → ℕ} (f : Computes s (fun x => digits (n x))) : Q s (fun x => (n x : ℚ)) := by
  apply ((Computes.const s [false]).pair (f.pair (Computes.const s (digits 1)))).change
  intro x
  have h : ¬ (n x : ℤ) < 0 := by omega
  simp [qcode,h]

end Q

theorem VecQ.mk (f : Q s a) (g : Q s b) (h : Q s c) : VecQ s (fun x => (a x,b x,c x)) :=
  f.pair (g.pair h)

theorem VecQ.x (f : VecQ s u) : Q s (fun i => (u i).1) := f.fst
theorem VecQ.y (f : VecQ s u) : Q s (fun i => (u i).2.1) := f.snd.fst
theorem VecQ.z (f : VecQ s u) : Q s (fun i => (u i).2.2) := f.snd.snd

theorem EntryQ.mk (f : VecQ s u) (g : VecQ s v) : EntryQ s (fun x => (u x,v x)) :=
  f.pair g

theorem EntryQ.start (f : EntryQ s t) : VecQ s (fun i => (t i).1) := f.fst
theorem EntryQ.stop (f : EntryQ s t) : VecQ s (fun i => (t i).2) := f.snd

macro "rat_compute" : tactic =>
  `(tactic| with_reducible (repeat' first
    | assumption
    | apply PairedInteger.Q.const
    | (apply PairedInteger.VecQ.x; assumption)
    | (apply PairedInteger.VecQ.y; assumption)
    | (apply PairedInteger.VecQ.z; assumption)
    | (apply PairedInteger.EntryQ.start; assumption)
    | (apply PairedInteger.EntryQ.stop; assumption)
    | apply PairedInteger.Q.add
    | apply PairedInteger.Q.sub
    | apply PairedInteger.Q.mul
    | apply PairedInteger.Q.div
    | apply PairedInteger.Q.neg
    | apply PairedInteger.Q.inv
    | apply PairedInteger.Q.pow
    | apply PairedInteger.Q.nat
    | apply PairedInteger.Q.abs
    | apply PairedInteger.Q.ite
    | apply PairedInteger.Q.lt
    | apply PairedInteger.Q.le
    | apply PairedInteger.Q.eq
    | apply PairedInteger.VecQ.mk
    | apply PairedInteger.EntryQ.mk))

#print axioms Q.div
#print axioms Q.pow
#print axioms Q.nat
#print axioms Q.ite
end PairedInteger
