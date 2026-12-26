import SolverBookWinding
import SolverBookBinding
import AcyclicBook
import KinematicConvex
import ShellChart

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V coords point Q)
open SaddleShell (mix3)
variable {a b p q : V} {M K : ℝ}

def hub (a b p : V) : Face := ⟨coords p,coords a,coords b⟩

private theorem lift_area {x : V} (h : Q M K x = 0) : x.z = M+K*(x.x-x.y) :=
  (sub_eq_zero.mp h).symm

theorem apex_eq (ha : Q M K a = 0) (hb : Q M K b = 0)
    (hp : Q M K p = 0) (hq : Q M K q = 0) (u : projected a b p < 0) :
    coords q = (hub a b p).atPoint
      ⟨projected a b q/projected a b p,projected q b p/projected a b p⟩ := by
  have h := u.ne
  ext <;> simp only [Face.atPoint,hub,coords,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] <;> field_simp <;>
    simp only [projected,SaddleKin.cross,SaddleKin.sub,lift_area ha,lift_area hb,
      lift_area hp,lift_area hq] <;> ring

theorem hub_shut {ι : Type} {P : ι → Face} {i j : ι} (ne : i ≠ j)
    (f : P i = hub a b p) (g : P j = hub a b q)
    (ha : Q M K a = 0) (hb : Q M K b = 0)
    (hp : Q M K p = 0) (hq : Q M K q = 0)
    (u : projected a b p < 0) (v : projected a b q < 0) : Shut P := by
  refine ⟨i,j,_,projected q b p/projected a b p,ne,div_pos_of_neg_of_neg v u,?_,?_,?_⟩
  · simp only [f,g,hub]
  · simp only [f,g,hub]
  rw [f,g]
  exact apex_eq ha hb hp hq u

def trim (a b : V) (t : ℝ) := point (mix3 (coords a) (coords b) t)

theorem trim_plane (ha : Q M K a = 0) (hb : Q M K b = 0) (t : ℝ) :
    Q M K (trim a b t) = 0 := by
  simp only [trim,point,mix3,coords,Q,lift_area ha,lift_area hb]
  ring

theorem trim_side (v : projected a b p < 0) {s t : ℝ} (h : s < t) :
    projected (trim a b s) (trim a b t) p < 0 := by
  have e : projected (trim a b s) (trim a b t) p = (t-s)*projected a b p := by
    simp only [trim,point,mix3,coords,projected,SaddleKin.cross,SaddleKin.sub]
    ring
  rw [e]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr h) v

#print axioms hub_shut
#print axioms trim_side
end TriangleTree.Book.Attach
end

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V)
open SaddleMount
open Comparisons Comparisons.Wing

variable {r : ℝ}

theorem reach_wide (h : Pair.Small r) : 6/r ≤ reach r/100000 := by
  have pr := h.pos
  unfold reach
  field_simp
  linarith only [h.drop 39 0,pow_pos pr 39]

private theorem area_bound {x y z T : ℝ} (p : 0 < T) (u : |x| ≤ T/100000)
    (v : |y| ≤ T/100000) (w : |z| ≤ T/100000) :
    (-T*(1001/1000)-x)*(-T-(-T*(1001/1000))) -
      (y-(-T*(1001/1000)))*(z-x) < 0 := by
  have a := Pair.abs_prod u (abs_of_pos p).le
  have b := Pair.abs_prod w (abs_of_pos p).le
  have c := Pair.abs_prod v u
  have d := Pair.abs_prod v w
  linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp c,abs_le.mp d,mul_pos p p]

theorem near_end {n : ℕ} {E : Type} [Fintype E] {s : ℝ}
    (G : Incidence E n) (S : Space r n) (a : s*s=1) :
    |(G.track S a).place 0| ≤ reach r/100000 := by
  let C := G.track S a
  have e : C.place 0 = C.line 0 := by simp [Balance.Chain.place,Balance.Chain.moment,Balance.Chain.speed]
  change |C.place 0| ≤ _
  rw [e]
  have p := S.pos
  refine (small_line G S a (long_chain C)).trans (le_trans ?_ (reach_wide S.toSmall))
  exact div_le_div_of_nonneg_right (by norm_num) p.le

variable {k : ℕ} (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

def topL := vertex (leftChain (K:=I) S) .left r 0
def topR := vertex (rightChain (K:=I) T) .right r 0

theorem same_side :
    projected (footL I S) (footR I T) (topL I S) < 0 ∧
    projected (footL I S) (footR I T) (topR I T) < 0 := by
  have a := (far_end (rows I) S (sign .left) (long_chain (leftChain (K:=I) S))).trans
    (reach_wide S.toSmall)
  have b := (far_end (cols I) T (sign .right) (long_chain (rightChain (K:=I) T))).trans
    (reach_wide T.toSmall)
  have p := reach_pos S.pos
  have l := area_bound p a b (near_end (rows I) S (sign .left))
  have u := area_bound p b a (near_end (cols I) T (sign .right))
  simp only [projected,SaddleKin.cross,SaddleKin.sub,footL,footR,topL,topR,vertex,Attach.lift,
    travel,Balance.Chain.ends,mul_one,leftChain,rightChain]
  constructor
  · exact l
  linarith only [u]

#print axioms same_side
end TriangleTree.Book.Attach
