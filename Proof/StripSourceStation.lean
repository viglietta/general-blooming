import StripSourceQuant

namespace SaddleMount.Strip.Source.Station
open ExplicitNormal EffectivePlane

def sign (right : Bool) : ℚ := if right then -1 else 1
def pitch (i : ℕ) : ℚ := 1/(1000*2^(4*i))
def center (i : ℕ) := 1+16/15*(pitch 0-pitch i)
def mid (i : ℕ) := center i + pitch i/2
def index (s : ℚ) (right : Bool) (i : ℕ) :=
  let a := 2*s^20*((i:ℚ)+1)
  ((i:ℚ)+1+a*(sign right*(1/s^3)))/(1-a*s^10)
def gap (s : ℚ) (right : Bool) (i : ℕ) :=
  (index s right (i+1)-index s right i)/mid i
def slope (s : ℚ) (right : Bool) (i : ℕ) :=
  (List.ofFn (fun j : Fin i => gap s right j.val)).foldl (·+·) 0
def adjust (s : ℚ) (right : Bool) (i : ℕ) :=
  (1/2+gap s right i*(pitch i-s^40)/4)/mid i
def finalU (s : ℚ) (N : ℕ) := center N+s^40/2
def finish (s : ℚ) (right : Bool) (N : ℕ) :=
  index s right N-slope s right N*finalU s N
def rise (s : ℚ) (right : Bool) (N : ℕ) :=
  (finish s right N+4/5*(1/s^40))/(finalU s N-9/10)

def supportRaw (s : ℚ) : Plane := ((-s^10,s^10,1),1/s^3)
def projectSide (w v : Plane) : Plane :=
  (EffectivePlane.project w.1 v.1,v.2-(dot v.1 w.1/dot w.1 w.1)*w.2)
def cutRaw (s : ℚ) (right : Bool) (i : ℕ) : Plane :=
  let t := (slope s right (i+1)+adjust s right i)/(1/s^40)
  projectSide (supportRaw s) ((if right then (-t,1,0) else (1,-t,0)),index s right (i+1)+1/2)
def rimRaw (s : ℚ) (right : Bool) (N : ℕ) : Plane :=
  let v := rise s right N
  let t := v/(1/s^40)
  projectSide (supportRaw s) ((if right then (-t,-1,0) else (-1,-t,0)),v*finalU s N-finish s right N)

open FreeNet.Distributed.DividerSpine (Chain)
open FreeNet.Distributed.Twelve (interceptAt)
open FreeNet.Distributed

theorem pitch_spec (i : ℕ) : (pitch i:ℝ) = DividerSpine.pitch i := by
  simp only [pitch,DividerSpine.pitch,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_one,pow_mul]
  norm_num

theorem center_spec (i : ℕ) : (center i:ℝ) = DividerSpine.center i := by
  simp [center,DividerSpine.center,pitch_spec]
theorem mid_spec (i : ℕ) : (mid i:ℝ) = DividerSpine.mid i := by
  simp [mid,DividerSpine.mid,center_spec,pitch_spec]
theorem index_spec (s : ℚ) (right : Bool) (i : ℕ) :
    (index s right i:ℝ) = interceptAt s (sign right) i := by
  simp [index,interceptAt,SaddleKin.intercept,SaddleKin.D]
theorem gap_spec (s : ℚ) (right : Bool) (i : ℕ) :
    (gap s right i:ℝ) = DividerSpine.step (interceptAt s (sign right)) i := by
  simp only [gap,DividerSpine.step,Rat.cast_div,Rat.cast_sub,index_spec,mid_spec]
theorem slope_spec (s : ℚ) (right : Bool) (i : ℕ) :
    (slope s right i:ℝ) = DividerSpine.slope (interceptAt s (sign right)) i := by
  induction i with
  | zero => simp [slope,DividerSpine.slope]
  | succ i ih =>
    rw [slope,List.ofFn_succ',List.concat_eq_append,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Rat.cast_add,gap_spec,DividerSpine.slope,←ih]
    rfl

structure Chart (s : ℚ) (right : Bool) (C : Chain) : Prop where
  width : C.w = (s:ℝ)^40
  idx : C.I = interceptAt s (sign right)

variable {s : ℚ} {right : Bool} {C : Chain}

theorem Chart.adjust_eq (h : Chart s right C) (i : ℕ) :
    (adjust s right i:ℝ) = C.adjust i := by
  simp only [adjust,Chain.adjust,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_one,Rat.cast_ofNat,pitch_spec,gap_spec,mid_spec,h.width,h.idx]

theorem Chart.final_eq (h : Chart s right C) :
    (finalU s C.n:ℝ) = C.last := by
  simp only [finalU,Chain.last,Chain.hi,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    center_spec,h.width]

theorem Chart.finish_eq (h : Chart s right C) :
    (finish s right C.n:ℝ) = C.finish := by
  simp only [finish,Chain.finish,Chain.rail,Rat.cast_sub,Rat.cast_mul,index_spec,slope_spec,h.idx,h.final_eq]

theorem Chart.rise_eq (h : Chart s right C) :
    (rise s right C.n:ℝ) = C.rise := by
  simp only [rise,Chain.rise,Chain.T,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_one,Rat.cast_ofNat,h.finish_eq,h.final_eq,h.width]

theorem supportRaw_eq (s : ℚ) :
    lift (supportRaw s).1 = Z s ∧ ((supportRaw s).2:ℝ) = 1/(s:ℝ)^3 := by
  simp only [supportRaw,lift,Z,Rat.cast_neg,Rat.cast_pow,Rat.cast_one,Rat.cast_div,and_self]

theorem project_eq (s : ℚ) (v : Plane) :
    lift (projectSide (supportRaw s) v).1 = projected s (lift v.1) ∧
      ((projectSide (supportRaw s) v).2:ℝ) =
        (v.2:ℝ)-(inner (lift v.1) (Z s)/len (Z s))*(1/(s:ℝ)^3) := by
  have e (a b : V) (r : ℚ) : lift (a-r • b) = lift a-(r:ℝ) • lift b := by
    simp [lift]
  simp only [projectSide,EffectivePlane.project,projected,e,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,←lift_dot,
    (supportRaw_eq s).1,(supportRaw_eq s).2,len,and_self]

theorem Chart.cut_eq (h : Chart s right C) (i : ℕ) :
    let d := rawCut C right i
    lift (cutRaw s right i).1 = projected s d ∧
    ((cutRaw s right i).2:ℝ) = C.I (i+1)+1/2-(inner d (Z s)/len (Z s))*(1/(s:ℝ)^3) := by
  simp only [cutRaw,(project_eq s _).1,(project_eq s _).2,rawCut]
  cases right <;> simp only [Bool.false_eq_true,↓reduceIte,lift,Rat.cast_neg,Rat.cast_one,
    Rat.cast_zero,Rat.cast_add,Rat.cast_ofNat,Rat.cast_div,Rat.cast_pow,slope_spec,index_spec,
    h.adjust_eq,h.idx,Chain.T,h.width,and_self]

theorem Chart.rim_eq (h : Chart s right C) :
    lift (rimRaw s right C.n).1 = tangentLine C s right ∧
    ((rimRaw s right C.n).2:ℝ) = C.rise*C.last-C.finish-along C s right*(1/(s:ℝ)^3) := by
  simp only [rimRaw,(project_eq s _).1,(project_eq s _).2,projected,tangentLine,along,H,Source.slope]
  cases right <;> simp only [Bool.false_eq_true,↓reduceIte,lift,Rat.cast_neg,Rat.cast_one,
    Rat.cast_zero,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,h.rise_eq,h.finish_eq,
    h.final_eq,Chain.T,h.width,and_self]

#print axioms Chart.cut_eq
#print axioms Chart.rim_eq
end SaddleMount.Strip.Source.Station
