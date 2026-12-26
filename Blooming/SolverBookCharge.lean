import SolverBookField
import GuardChord

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {r a t u y z : ℝ} {i j k : ℕ} {p : Profile} {b e : Band} {d : Side}
open GuardChord (attachment attachment_range attachment_rise chord_at saddle_bound
  tangent_bound reach_big)

theorem remote (d : Side) (g : Prop) (s : Pair.Small r) (v : bounded b)
    (wi : |center i| ≤ 1/r) (wj : |center j| ≤ 1/r)
    {A I : ℝ} (a : |A| ≤ 2*r^39) (l : |I| ≤ 2/r)
    (lo : -(11/10)*GuardChord.reach r ≤ t) (hi : t ≤ -(9/10)*GuardChord.reach r) :
    Field d r i j b g (FanSample.hinge d r I A t) := by
  have pr := s.pos
  have p := pow_pos pr 10
  have w := pow_pos pr 20
  have h := attachment_rise s (Attach.sign d) l a wj
    (saddle_bound s wi wj) (tangent_bound s wj) (abs_of_pos (pow_pos pr 44)).le lo hi
  rw [chord_at] at h
  have e : d.base (FanSample.hinge d r I A t).z = d.base 1 * (attachment r (d.base 1) I A t).2 := by
    cases d <;> simp only [Side.base,FanSample.hinge,Side.hinge,SaddleKin.leftH,
      SaddleKin.rightH,attachment] <;> ring
  have main : r^10*GuardChord.reach r/2 + r^44 ≤
      d.base (FanSample.hinge d r I A t).z - support r i j t := by
    rw [e,support,Attach.tangent]
    unfold center at *
    linarith only [h]
  have m : 1 ≤ GuardChord.reach r := by linarith only [reach_big s]
  have nn : 0 ≤ r^10*GuardChord.reach r := mul_nonneg p.le (by linarith only [m])
  have u : 1/r ≤ GuardChord.reach r := by
    unfold GuardChord.reach
    exact one_div_le_one_div_of_le (pow_pos pr 40) (by linarith only [s.drop 40 1,pr])
  have bound := Pair.abs_prod (abs_of_pos (pow_pos pr 24)).le v.1
  have near : |t-center j-r^24*b.lo| ≤ 3*GuardChord.reach r := by
    rw [abs_le]
    constructor <;> linarith only [lo,hi,abs_le.mp bound,abs_le.mp wj,u,m,s.drop 24 0]
  have dist := (Band.dist_le (pow_pos pr 24) (I:=b) (x:=t-center j)
    ⟨le_rfl,b.ordered⟩).trans near
  have z := mul_le_mul_of_nonneg_right (s.drop 20 10)
    (show 0 ≤ GuardChord.reach r by linarith only [m])
  rw [Field,hinge_Y]
  constructor
  · unfold fee
    linarith only [z,main,mul_le_mul_of_nonneg_left dist w.le,nn,pow_pos pr 44]
  intro _
  linarith only [nn,main,s.mono (i:=46) (j:=44) (by decide)]

theorem endpoint {n : ℕ} {E : Type} [Fintype E] (G : Attach.Incidence E n)
    (S : Space r n) (d : Side) (h : i < n) (q : k = i ∨ k = i+1)
    (g : Prop) (v : bounded b) (w : |center j| ≤ 1/r) :
    Field d r i j b g (Attach.vertex (G.track S (Attach.sign d)) d r k) := by
  let C := G.track S (Attach.sign d)
  rw [vertex_eq C d S.toSmall h q]
  obtain ⟨a,u⟩ := times C (show k ≤ n by omega)
  have p := attachment_range S.toSmall a (by linarith only [u]) (by norm_num : |(0:ℝ)| ≤ 1/2)
  rw [add_zero] at p
  exact remote d g S.toSmall v (Attach.bounds S h) w
    (Attach.small_rate G S (Attach.sign d) h) (Attach.small_line G S (Attach.sign d) h) p.1 p.2

#print axioms remote
#print axioms endpoint
end TriangleTree.Book.Clear
