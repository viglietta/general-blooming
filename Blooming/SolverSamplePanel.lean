import SolverSampleBody
import SolverBookBar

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

theorem from_plane {B : FreeNet.Distributed.Twelve.Rail r}
    (a : d.plane B.i (Front.tilt B) (r^10) B.A P) : P = Front.lift d B (d.Y P,P.z) := by
  cases d
  · exact V.ext a rfl rfl
  · exact V.ext rfl a rfl

private theorem on_rim {B : FreeNet.Distributed.Twelve.Rail r} (s : Front.Sound d B) :
    let H := Front.hinge d B (Front.center B)
    (d.Y H,H.z) ∈ Front.Rim B := by
  intro H
  let x := SaddleMount.GuardChord.attachment r B.s B.I B.A (Front.center B)
  have a : Front.lift d B x = H := s.joint _
  refine ⟨Front.center B,by rw [sub_self,abs_zero]; norm_num,?_⟩
  rw [← a]
  exact Prod.ext (Front.along d B x).1 (Front.along d B x).2

theorem panel
    (hp : (assemble G S d h L ok (fun j => bounds T (cap j)) len).contains P) :
    ∃ t, ∃ lo : 1 ≤ t, ∃ hi : t ≤ 501/500,
      (d.Y P,P.z) ∈ Front.Panel (bar G S d h t lo hi) ∧
      P = Front.lift d (bar G S d h t lo hi) (d.Y P,P.z) := by
  obtain ⟨v,t,R,a,b,l,g,hc,e⟩ := decompose G S d h L ok (fun j => bounds T (cap j)) len hp
  have lo := (times (G.track S (sign d)) h.le).1.trans l
  have hi : t ≤ 501/500 := g.trans ((times (G.track S (sign d)) (i:=i+1) h).2.trans (by norm_num))
  let B := bar G S d h t lo hi
  let H := Front.hinge d B (Front.center B)
  refine ⟨t,lo,hi,?_,from_plane d (on_blade G S T d h L ok cap len hp)⟩
  refine ⟨(d.Y H,H.z),on_rim d (bar_sound G S d h t lo hi),
    (d.Y R,R.z),core_body G S T d h L ok cap len hc,v,1-v,a,sub_nonneg.mpr b,by ring,?_⟩
  rw [e,along_mix]
  rfl

theorem roll_move {t : ℝ} {lo : 1 ≤ t} {hi : t ≤ 501/500}
    (eq : P = Front.lift d (bar G S d h t lo hi) (d.Y P,P.z)) (x : ℝ) :
    roll d r i ((G.track S (sign d)).slope i / reach r) x P =
      Front.move d (bar G S d h t lo hi) x (d.Y P,P.z) := by
  rw [Front.move,← eq]
  rfl

#print axioms panel
#print axioms roll_move

end TriangleTree.FanSample
