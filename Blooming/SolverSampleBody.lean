import SolverSampleDecompose
import DividerPoseSafeCore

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

include S T in
private theorem sample_body {j : ℕ} {a : ℝ} {p : Profile}
    (x : i < n) (y : j < N) (b : Fits p) (f : Bool) :
    let R := point d r i j a p (atEnd p f)
    (d.Y R,R.z) ∈ Front.Body r := by
  intro R
  have l := S.pos
  have z := level_bound S.toSmall (i:=i) (j:=j) (bounds S x) (bounds T y) b f
  constructor
  · change |d.Y R| ≤ 1/r
    have v : center j ≤ N := by unfold center; exact_mod_cast y
    have g : 1 ≤ 1/r := (le_div_iff₀ l).mpr (by linarith only [S.tiny])
    have c := SaddleMount.Pair.abs_prod (abs_of_pos (pow_pos l 24)).le (b.endpoint f)
    rw [abs_of_pos (sample_inside (i:=i) (j:=j) (a:=a) d S.toSmall (bounds S x) (bounds T y) b f).ahead]
    rw [along,longitudinal]
    have q : 1/(1000*r) = (1/r)/1000 := by field_simp
    linarith only [v,T.room,g,q,(abs_le.mp c).2,S.drop 24 0]
  · change |R.z| ≤ r^6
    have t : |height r i j p (atEnd p f)| ≤ r^6 := by
      linarith only [z,S.drop 18 6,pow_pos l 18]
    cases d
    · exact t
    · simpa only [R,point,expose,signed,abs_neg] using t

theorem along_mix (d : Side) (X Y : V) (v : ℝ) :
    d.Y (add (sm v X) (sm (1-v) Y)) = v*d.Y X + (1-v)*d.Y Y := by cases d <;> rfl

theorem core_body
    (hc : (assemble G S d h L ok (fun j => bounds T (cap j)) len).core R) :
    (d.Y R,R.z) ∈ Front.Body r := by
  let C := assemble G S d h L ok (fun j => bounds T (cap j)) len
  have body (k : Fin (m+1)) : (d.Y (C.sample k),(C.sample k).z) ∈ Front.Body r :=
    sample_body S T d h (cap (cell (Fin.cast len k))) (ok _) (upper (Fin.cast len k))
  obtain ⟨j,k,v,a,b,rfl⟩ := hc
  rw [along_mix]
  exact Front.convex_body r (body j) (body k) a (sub_nonneg.mpr b) (by ring)

private theorem mix_plane {d : Side} {i a t b : ℝ} {X Y : V} (v : ℝ)
    (u : d.plane i a t b X) (w : d.plane i a t b Y) :
    d.plane i a t b (add (sm v X) (sm (1-v) Y)) := by
  cases d <;> simp only [Side.plane,leftPlane,rightPlane,add,sm] at u w ⊢ <;> rw [u,w] <;> ring

theorem on_blade
    (hp : (assemble G S d h L ok (fun j => bounds T (cap j)) len).contains P) :
    d.plane (center i) (tangent r i) (r^10) ((G.track S (sign d)).slope i / reach r) P := by
  obtain ⟨v,t,R,_,_,_,_,hc,rfl⟩ := decompose G S d h L ok (fun j => bounds T (cap j)) len hp
  let C := G.track S (sign d)
  let H := hinge d r (C.line i) (C.slope i / reach r) (travel r t)
  have a : d.plane (center i) (tangent r i) (r^10) (C.slope i / reach r) H :=
    ((on_line S h d (C.slope i / reach r) H).mpr (by
      change H = hinge d r (C.line i) (C.slope i / reach r) (d.Y H)
      unfold H
      rw [hinge_Y])).1
  have b : d.plane (center i) (tangent r i) (r^10) (C.slope i / reach r) R := Chart.core_plane hc
  exact mix_plane v a b

#print axioms core_body
#print axioms on_blade

end TriangleTree.FanSample
