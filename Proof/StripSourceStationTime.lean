import StripSourceRecord

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane Strip Strip.Source
open FreeNet.BitGrid (Height)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)

theorem sum_height (l : List ℚ) {k : ℕ} (h : ∀ a ∈ l, (qcode a).length ≤ k) :
    Height (l.length*(k+1)) ((l.foldl (·+·) 0:ℚ):ℝ) := by
  suffices ∀ p : ℚ, ∀ i, Height i (p:ℝ) →
      Height (i+l.length*(k+1)) ((l.foldl (·+·) p:ℚ):ℝ) by
    simpa using this 0 0 (by rw [Rat.cast_zero]; exact Height.zero)
  induction l with
  | nil =>
    intro p i hp
    simpa
  | cons a l ih =>
    intro p i hp
    have e : Height (i+k+1) ((p+a:ℚ):ℝ) := by
      rw [Rat.cast_add]
      exact hp.add (q_height (h a (List.mem_cons_self ..)))
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
    exact (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _ _ e).mono (by omega)

variable {X : Type} {s : X → Word} {v : X → ℚ} {l : X → List ℚ} {i k : X → ℕ}

theorem Q.sum_list (a : Computes s (fun x => pack qcode (l x))) :
    Q s (fun x => (l x).foldl (·+·) 0) := by
  let src := fun y : ℚ × ℚ => pairWords (qcode y.1) (qcode y.2)
  have f : Q src Prod.fst := (Computes.source src).fst
  have g : Q src Prod.snd := (Computes.source src).snd
  have j := Tally.length a
  have b := ((Tally.const s 3).mul (j.mul (j.add (Tally.const s 1)))).add (Tally.const s 7)
  refine fold_time (f:=qcode) (g:=qcode) (u:=(·+·)) (a:=fun _ => 0) (l:=l)
    (f.add g) (Q.const s 0) a b ?_
  intro x t u e
  obtain ⟨m,h⟩ := tail_limit qcode t u (k:=(pack qcode (l x)).length) (by rw [←e])
  exact q_length ((sum_height t h).mono (Nat.mul_le_mul_right _ m))

theorem Tally.stationPitch (h : Tally s i) : Q s (fun x => Station.pitch (i x)) :=
  (Q.const s 1).div ((Q.const s 1000).mul ((Tally.const s 4).mul h).binaryPower)

theorem Tally.stationCenter (h : Tally s i) : Q s (fun x => Station.center (i x)) :=
  (Q.const s 1).add ((Q.const s (16/15)).mul ((Q.const s (Station.pitch 0)).sub h.stationPitch))

theorem Tally.stationMid (h : Tally s i) : Q s (fun x => Station.mid (i x)) :=
  h.stationCenter.add (h.stationPitch.div (Q.const s 2))

theorem Q.stationIndex (f : Q s v) (right : Bool) (h : Tally s i) :
    Q s (fun x => Station.index (v x) right (i x)) :=
  let z := h.asRat.add (Q.const s 1)
  let a := ((Q.const s 2).mul (f.pow 20)).mul z
  (z.add (a.mul ((Q.const s (Station.sign right)).mul ((Q.const s 1).div (f.pow 3))))).div
    ((Q.const s 1).sub (a.mul (f.pow 10)))

theorem Q.stationGap (f : Q s v) (right : Bool) (h : Tally s i) :
    Q s (fun x => Station.gap (v x) right (i x)) :=
  ((f.stationIndex right (h.add (Tally.const s 1))).sub (f.stationIndex right h)).div h.stationMid

theorem Q.stationSlope (f : Q s v) (right : Bool) (h : Tally s i) :
    Q s (fun x => Station.slope (v x) right (i x)) := by
  let idx := Computes.num (n:=i)
  let ctx := Computes.extend s idx
  have t : Tally ctx (fun y => y.2.val) := Computes.inner s idx
  have g : Q ctx (fun y => v y.1) := f.weaken idx
  have a := packedRange (code:=qcode) h (fun x j => Station.gap (v x) right j.val)
    (g.stationGap right t)
  simp only [PathList.range_eq] at a
  exact Q.sum_list a

theorem Q.stationAdjust (f : Q s v) (right : Bool) (h : Tally s i) :
    Q s (fun x => Station.adjust (v x) right (i x)) :=
  ((Q.const s (1/2)).add
    (((f.stationGap right h).mul (h.stationPitch.sub (f.pow 40))).div (Q.const s 4))).div h.stationMid

theorem Q.stationFinal (f : Q s v) (h : Tally s i) :
    Q s (fun x => Station.finalU (v x) (i x)) :=
  h.stationCenter.add ((f.pow 40).div (Q.const s 2))

theorem Q.stationFinish (f : Q s v) (right : Bool) (h : Tally s i) :
    Q s (fun x => Station.finish (v x) right (i x)) :=
  (f.stationIndex right h).sub ((f.stationSlope right h).mul (f.stationFinal h))

theorem Q.stationRise (f : Q s v) (right : Bool) (h : Tally s i) :
    Q s (fun x => Station.rise (v x) right (i x)) :=
  ((f.stationFinish right h).add ((Q.const s (4/5)).mul ((Q.const s 1).div (f.pow 40)))).div
    ((f.stationFinal h).sub (Q.const s (9/10)))

theorem Q.supportRaw (f : Q s v) : PlaneQ s (fun x => Station.supportRaw (v x)) :=
  PlaneQ.mk (VecQ.mk (f.pow 10).neg (f.pow 10) (Q.const s 1)) ((Q.const s 1).div (f.pow 3))

theorem PlaneQ.projectSide {a b : X → Plane} (f : PlaneQ s a) (g : PlaneQ s b) :
    PlaneQ s (fun x => Station.projectSide (a x) (b x)) :=
  PlaneQ.mk (f.normal.project g.normal)
    (g.height.sub (((g.normal.dot f.normal).div (f.normal.dot f.normal)).mul f.height))

theorem Q.cutRaw (f : Q s v) (right : Bool) (h : Tally s i) :
    PlaneQ s (fun x => Station.cutRaw (v x) right (i x)) := by
  have j := h.add (Tally.const s 1)
  have t := ((f.stationSlope right j).add (f.stationAdjust right h)).div
    ((Q.const s 1).div (f.pow 40))
  have z := (f.stationIndex right j).add (Q.const s (1/2))
  cases right
  · exact f.supportRaw.projectSide (PlaneQ.mk (VecQ.mk (Q.const s 1) t.neg (Q.const s 0)) z)
  · exact f.supportRaw.projectSide (PlaneQ.mk (VecQ.mk t.neg (Q.const s 1) (Q.const s 0)) z)

theorem Q.rimRaw (f : Q s v) (right : Bool) (h : Tally s i) :
    PlaneQ s (fun x => Station.rimRaw (v x) right (i x)) := by
  have j := f.stationRise right h
  have t := j.div ((Q.const s 1).div (f.pow 40))
  have z := (j.mul (f.stationFinal h)).sub (f.stationFinish right h)
  cases right
  · exact f.supportRaw.projectSide (PlaneQ.mk (VecQ.mk (Q.const s (-1)) t.neg (Q.const s 0)) z)
  · exact f.supportRaw.projectSide (PlaneQ.mk (VecQ.mk t.neg (Q.const s (-1)) (Q.const s 0)) z)

theorem Q.base (f : Q s v) (h : Tally s k) : PlaneQ s (fun x => Station.base (v x) (k x)) :=
  f.supportRaw.rootPlane h

theorem Q.pin (f : Q s v) (right : Bool) (h : Tally s k) (j : Tally s i) :
    PlaneQ s (fun x => Station.pin (v x) right (k x) (i x)) :=
  (f.base h).tangentPlane (f.cutRaw right j) h

theorem Q.rim (f : Q s v) (right : Bool) (h : Tally s k) (j : Tally s i) :
    PlaneQ s (fun x => Station.rim (v x) right (k x) (i x)) :=
  (f.base h).tangentPlane (f.rimRaw right j) h

#print axioms Q.pin
#print axioms Q.rim
end PairedInteger
