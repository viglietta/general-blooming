import StripPositiveArc

noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell (Point UnitRange sqDist)
open SaddleShell.DividerMotion (Initial Active Joint Shallow Tree Plate)
open Real
variable {n : ℕ} {I : SingleCut.Instance n} {r D ε M μ t η u : ℝ}
    {Z : Scheme I} {S : Scale I r D}

def baseN (F : Frame) := sm (-1) F.y
def bladeN (F : Frame) (φ : ℝ) := sub (sm (cos φ) F.y) (sm (sin φ) F.x)
def aperture (p q : V) := arccos (-dot p q)

theorem baseN_sq (F : Frame) : sq (baseN F) = 1 := by
  simpa [baseN,SaddleKin.sq,dot,sm] using F.sy

theorem bladeN_sq (F : Frame) (φ : ℝ) : sq (bladeN F φ) = 1 := by
  rw [show sq (bladeN F φ) = (cos φ)^2*sq F.y + (sin φ)^2*sq F.x -
      2*sin φ*cos φ*dot F.x F.y by
        simp only [bladeN,SaddleKin.sq,sub,sm,dot]
        ring,F.sy,F.sx,F.xy]
  linarith only [sin_sq_add_cos_sq φ]

theorem baseN_read (F : Frame) (p : Point) :
    dot (baseN F) (sub (point p) F.origin) = -(F.basis p).2.1 := by
  change dot _ _ = -dot F.y (sub (point p) F.origin)
  simp [baseN,dot,sm]
  ring

theorem bladeN_read (F : Frame) (φ : ℝ) (p : Point) :
    dot (bladeN F φ) (sub (point p) F.origin) =
      -(SaddleShell.Placement.reflected φ (F.basis p)).2.1 := by
  change dot _ _ = -(dot F.x (sub (point p) F.origin)*sin φ - dot F.y (sub (point p) F.origin)*cos φ)
  simp only [bladeN,sub,sm,dot]
  ring

theorem bladeN_dot (F : Frame) (φ : ℝ) : -dot (baseN F) (bladeN F φ) = cos φ := by
  rw [show -dot (baseN F) (bladeN F φ) = cos φ*sq F.y - sin φ*dot F.x F.y by
    simp only [baseN,bladeN,SaddleKin.sq,sub,sm,dot];ring,F.sy,F.xy]
  ring

theorem bladeN_cross (F : Frame) (φ : ℝ) :
    cross (bladeN F φ) (baseN F) = sm (sin φ) F.z := by
  rw [show cross (bladeN F φ) (baseN F) =
      sm (sin φ) (sub (sm (sq F.y) F.z) (sm (dot F.y F.z) F.y)) by
    ext <;> simp only [baseN,bladeN,Frame.x,cross,sub,sm,SaddleKin.sq,dot] <;> ring,
    F.sy,F.orth]
  ext <;> simp [sm,sub]

variable {p q v w : V} {δ φ : ℝ}

theorem aperture_cos (a : sq p = 1) (b : sq q = 1) :
    cos (aperture p q) = -dot p q := by
  have h := dot_le p q
  rw [unit_len a,unit_len b,one_mul] at h
  exact cos_arccos (by linarith only [(abs_le.mp h).2]) (by linarith only [(abs_le.mp h).1])

theorem near_cos (a : sq p = 1) (b : sq w = 1) (x : sep p v ≤ δ) (y : sep q w ≤ δ) :
    |(-dot p q) - (-dot v w)| ≤ 2*δ := by
  have z := dot_le p (sub q w)
  have t := dot_le (sub p v) w
  rw [unit_len a,one_mul] at z
  rw [unit_len b,mul_one] at t
  rw [show -dot p q - -dot v w = -(dot p (sub q w) + dot (sub p v) w) by
    simp only [dot,sub]; ring,abs_neg,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (z.trans y) (t.trans x))

theorem normal_frame (a : sq p = 1) (b : sq q = 1)
    (s : 0 < sin (aperture p q)) (o : V) :
    ∃ G : Frame, G.origin = o ∧ baseN G = p ∧ bladeN G (aperture p q) = q := by
  let φ := aperture p q
  let y := sm (-1) p
  let z := sm (sin φ)⁻¹ (cross q p)
  have w : sq y = 1 := by simpa [y,SaddleKin.sq,dot,sm] using a
  have c : cos φ = -dot p q := aperture_cos a b
  have x : sq (cross q p) = (sin φ)^2 := by
    rw [Frame.cross_length,Frame.flip q p,a,b]
    have u := sin_sq_add_cos_sq φ
    rw [c,neg_sq] at u
    linarith only [u]
  have n : sin φ ≠ 0 := s.ne'
  have f : sq z = 1 := by
    rw [show sq z = ((sin φ)⁻¹)^2*sq (cross q p) by
      simp only [z,SaddleKin.sq,dot,sm]; ring,x,←mul_pow,inv_mul_cancel₀ n,one_pow]
  have r : dot y z = 0 := by simp only [y,z,dot,cross,sm]; ring
  let G : Frame := ⟨o,y,z,w,f,r⟩
  have t : G.x = sm (sin φ)⁻¹ (sub (sm (dot p q) p) (sm (sq p) q)) := by
    change cross y z = _
    ext <;> simp only [y,z,dot,cross,sm,SaddleKin.sq,sub] <;> ring
  refine ⟨G,rfl,?_,?_⟩
  · change sm (-1) (sm (-1) p) = p
    ext <;> simp [sm]
  change sub (sm (cos φ) y) (sm (sin φ) G.x) = q
  rw [t,c,a]
  ext <;> simp only [y,sm,sub] <;> field_simp <;> ring

#print axioms normal_frame
end SaddleMount.Strip.Positive
end
