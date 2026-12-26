import SolverSamplePanel
import SolverSampleFork
import SolverSampleDistance

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach
variable {r : ℝ} {m n i u N : ℕ} {P R : V}
    {E : Type} [Fintype E] (G : Incidence E n) (S : Space r n) (T : Space r N)
    (d : Side) (h : i < n) (L : FanSample.Strip u) (ok : ∀ j, Fits (L.profile j))
    (cap : ∀ j, L.station j < N) (len : m+1 = 2*u)

namespace Junction

abbrev value (C : Balance.Chain n) (r : ℝ) (i : ℕ) := C.slope i / reach r

structure Surface (C : Balance.Chain n) (d : Side) (r : ℝ) (i : ℕ) (P : V) : Prop where
  on_plane : d.plane (center i) (tangent r i) (r^10) (value C r i) P
  split : ∃ (v t : ℝ) (R : V), 0 ≤ v ∧ v ≤ 1 ∧ C.time i ≤ t ∧ t ≤ C.time (i+1) ∧
    d.plane (center i) (tangent r i) (r^10) (value C r i) R ∧ (d.Y R,R.z) ∈ Front.Body r ∧
    P = add (sm v (hinge d r (C.line i) (value C r i) (travel r t))) (sm (1-v) R)

theorem surface
    (hp : (assemble G S d h L ok (fun j => bounds T (cap j)) len).contains P) :
    Surface (G.track S (sign d)) d r i P := by
  refine ⟨on_blade G S T d h L ok cap len hp,?_⟩
  obtain ⟨v,t,Q,a,b,l,g,c,e⟩ := decompose G S d h L ok (fun j => bounds T (cap j)) len hp
  exact ⟨v,t,Q,a,b,l,g,Chart.core_plane c,core_body G S T d h L ok cap len c,e⟩

def countAt (d : Side) (r : ℝ) (P : V) := -(r^40)*d.Y P
def level (r : ℝ) (P : V) := r^3 * Front.depth r P

abbrev track := G.track S (sign d)
abbrev rail := bar G S d h 1 le_rfl (by norm_num)
abbrev image (i : ℕ) := roll d r i (value (track G S d) r i)

theorem valid : Front.Sound d (rail G S d h) := bar_sound _ _ _ _ _ _ _

include h in
theorem core_limits
    (u : d.plane (center i) (tangent r i) (r^10) (value (track G S d) r i) R)
    (v : (d.Y R,R.z) ∈ Front.Body r) (x : ℝ) :
    |countAt d r (image G S d i x R)| ≤ r^8 ∧ |level r R - 1| ≤ r^8 := by
  have p := S.pos
  have a := valid G S d h
  have z := from_plane (B:=rail G S d h) d u
  have j := a.core_depth v
  have k := a.core_shift v x
  rw [← z] at j
  rw [Front.move,← z] at k
  constructor
  · have f := SaddleMount.Pair.abs_prod (abs_of_pos (pow_pos p 40)).le k
    rw [show r^40 * (2*(1/r)) = 2*r^39 by field_simp] at f
    rw [countAt,neg_mul,abs_neg]
    exact f.trans (by linarith only [S.drop 39 8,pow_pos p 39])
  · have f := SaddleMount.Pair.abs_prod (abs_of_pos (pow_pos p 3)).le j
    rw [mul_sub,mul_one_div_cancel (pow_pos p 3).ne'] at f
    unfold level
    linarith only [f,S.drop 9 8,pow_pos p 9]

include h in
theorem project (p : Surface (track G S d) d r i P) (x : ℝ) :
    let C := track G S d
    Slice (r^8) (C.time i) (C.time (i+1)) (countAt d r (image G S d i x P)) (level r P) := by
  intro C
  obtain ⟨v,t,R,l,b,f,g,u,w,e⟩ := p.split
  obtain ⟨y,z⟩ := core_limits G S d h u w x
  refine ⟨1-v,t,_,_,sub_nonneg.mpr b,sub_le_self _ l,f,g,y,z,?_,?_⟩
  · rw [e,countAt,image,roll_affine]
    have a : C.line i = interceptAt r (d.base 1) i := rfl
    rw [a,roll_fixed,along_mix,hinge_Y]
    unfold countAt
    linarith only [congrArg (v * ·) (travel_scaled S.toSmall t)]
  · let H := hinge d r (C.line i) (value C r i) (travel r t)
    have k : Q (1/r^3) (r^10) H = 0 := Front.hinge_q d (rail G S d h) _
    have a := interpolate_Q R H (1-v) k
    rw [sub_sub_cancel] at a
    rw [e,level,level]
    unfold Front.depth
    rw [a]
    ring

#print axioms project
end Junction

end TriangleTree.FanSample
