import FiniteDrawing

noncomputable section
namespace FiniteDrawing
open SaddleShell
open scoped Classical
variable {F : Type} (D : Data F) {r : ContactPolicy} {k : ℝ}

def scale (k : ℝ) : Data F := fun d =>
  (D d).image (fun v => (k • v.1,k • v.2))

theorem scale_shape (k : ℝ) (d : F) :
    polygon (scale D k) d = (fun P => k • P) '' polygon D d := by
  have e : Prod.fst '' (↑(scale D k d) : Set (Point × Point)) =
      (fun P => k • P) '' (Prod.fst '' (↑(D d) : Set (Point × Point))) := by
    rw [scale, Finset.coe_image, Set.image_image, Set.image_image]
  rw [polygon,e,polygon]
  exact ((LinearMap.lsmul ℝ Point k).image_convexHull _).symm

theorem undo (h : k ≠ 0) : scale (scale D k) k⁻¹ = D := by
  funext d
  simp only [scale,Finset.image_image]
  have f : (fun v : Point × Point => (k⁻¹ • v.1,k⁻¹ • v.2)) ∘
      (fun v => (k • v.1,k • v.2)) = id := by
    funext v; simp [inv_smul_smul₀ h]
  rw [f, Finset.image_id]

theorem dist (k : ℝ) (P Q : Point) : sqDist (k • P) (k • Q) = k^2 * sqDist P Q := by
  simp only [sqDist,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem single_scale {P : Point} {d : F} (h : single (scale D k) (k • P) d) :
    single D P d := fun e he => h _ (by rw [scale_shape]; exact ⟨P,he,rfl⟩)

def dilate (M : Motion D r) (h : k ≠ 0) : Motion (scale D k) r where
  send d P t := k • M.send d (k⁻¹ • P) t
  continuous := by
    intro d P hp
    rw [scale_shape] at hp
    obtain ⟨Q,hq,rfl⟩ := hp
    simp only [inv_smul_smul₀ h]
    exact (M.continuous d Q hq).const_smul k
  start := by
    intro d P hp
    rw [scale_shape] at hp
    obtain ⟨Q,hq,rfl⟩ := hp
    rw [inv_smul_smul₀ h,M.start d Q hq]
  finish := by
    intro d v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    simp only [inv_smul_smul₀ h,M.finish d w hw]
  rigid := by
    intro d P hp Q hq t ht
    rw [scale_shape] at hp hq
    obtain ⟨X,hx,rfl⟩ := hp
    obtain ⟨Y,hy,rfl⟩ := hq
    rw [dist,dist,inv_smul_smul₀ h,inv_smul_smul₀ h,M.rigid d X hx Y hy t ht]
  retains := by
    intro d e P hp hq eq t ht
    rw [scale_shape] at hp hq
    obtain ⟨X,hx,rfl⟩ := hp
    obtain ⟨Y,hy,f⟩ := hq
    have id : Y = X := by
      simpa only [inv_smul_smul₀ h] using congrArg (fun P : Point => k⁻¹ • P) f
    subst Y
    have he : M.send d X 4 = M.send e X 4 := by
      simpa only [inv_smul_smul₀ h] using congrArg (fun P : Point => k⁻¹ • P) eq
    rw [inv_smul_smul₀ h,M.retains d e X hx hy he t ht]
  safe := by
    intro d e P hp Q hq t ht eq
    rw [scale_shape] at hp hq
    obtain ⟨X,hx,rfl⟩ := hp
    obtain ⟨Y,hy,rfl⟩ := hq
    have he : M.send d X t = M.send e Y t := by
      simpa only [inv_smul_smul₀ h] using congrArg (fun P : Point => k⁻¹ • P) eq
    have z := M.safe d e X hx Y hy t ht he
    cases r with
    | original => exact congrArg (fun P : Point => k • P) z
    | openFaces => exact fun a b => z (single_scale D a) (single_scale D b)

theorem scale_iff (h : k ≠ 0) (r : ContactPolicy) :
    Nonempty (Motion (scale D k) r) ↔ Nonempty (Motion D r) := by
  constructor
  · rintro ⟨M⟩
    rw [← undo D h]
    exact ⟨dilate _ M (inv_ne_zero h)⟩
  · exact fun ⟨M⟩ => ⟨dilate _ M h⟩

#print axioms scale_iff
end FiniteDrawing
