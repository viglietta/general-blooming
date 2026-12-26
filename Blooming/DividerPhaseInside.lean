import DividerSite
import ActualFacesSpace

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin (Side point coords turn_origin)
open SaddleShell (Point mix3)
open SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Scale I r D}

theorem inside_image {B : Set SaddlePolygon.Point} {C : Set Point}
    (f : SaddlePolygon.Point → Point) (g : Point → SaddlePolygon.Point)
    (mix : ∀ p q u, f (SaddlePolygon.Ortho.mix p q u) = mix3 (f p) (f q) u)
    (cont : Continuous g) (back : ∀ p, g (f p) = p)
    (image : ∀ y, y ∈ C ↔ ∃ x ∈ B, f x = y)
    {x : SaddlePolygon.Point} (hx : x ∈ interior B) :
    f x ∈ relativeInterior C := by
  let L : AffineSubspace ℝ Point := {
    carrier := Set.range f
    smul_vsub_vadd_mem' := by
      rintro t _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ ⟨w,rfl⟩
      refine ⟨SaddlePolygon.Ortho.mix (SaddlePolygon.Ortho.mix w p (2*t))
        (SaddlePolygon.Ortho.mix w q (-2*t)) (1/2),?_⟩
      rw [mix,mix,mix]
      change _ = t • (f p - f q) + f w
      ext <;> simp [mix3] <;> ring }
  have span : affineSpan ℝ C ≤ L := by
    apply affineSpan_le_of_subset_coe
    intro y hy
    obtain ⟨w,_,rfl⟩ := (image y).mp hy
    exact ⟨w,rfl⟩
  have mem : f x ∈ C := (image _).mpr ⟨x,interior_subset hx,rfl⟩
  let a : affineSpan ℝ C := ⟨f x,subset_affineSpan ℝ _ mem⟩
  have c : Continuous fun z : affineSpan ℝ C => g z.val := cont.comp continuous_subtypeVal
  have h : g a.val ∈ interior B := by rw [show a.val = f x from rfl,back]; exact hx
  refine ⟨a,mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
  apply Filter.mem_of_superset (c.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp h))
  intro z hz
  change g z.val ∈ B at hz
  refine (image _).mpr ⟨_,hz,?_⟩
  obtain ⟨p,e⟩ := (show z.val ∈ Set.range f from span z.property)
  rw [← e,back]

namespace Inside
variable {d : Side} {R : Rail r} (H : Front.Sound d R)
open Front (inclination move along rotate)

def project (d : Side) (p : Point) : SaddlePolygon.Point :=
  (d.Y (point p),(point p).z)

theorem project_cont (d : Side) : Continuous (project d) := by
  cases d <;> unfold project <;> simp only [Side.Y,point] <;> fun_prop

def read (p : Point) : SaddlePolygon.Point :=
  project d (H.sectionFrame.basis.symm
    (SaddleShell.turn 0 0 (inclination d R 0-inclination d R (Front.flat d R))
      (H.sectionFrame.basis p)))

theorem read_cont : Continuous (read H) := by
  apply (project_cont d).comp
  unfold SaddleShell.turn
  fun_prop

theorem read_flat (x : SaddlePolygon.Point) :
    read H (coords (move d R (Front.flat d R) x)) = x := by
  rw [read,H.compare,Homeomorph.symm_apply_apply]
  simp only [move,rotate,turn_origin]
  exact Prod.ext (along d R x).1 (along d R x).2

include H in
theorem mix_flat (x y : SaddlePolygon.Point) (u : ℝ) :
    coords (move d R (Front.flat d R) (SaddlePolygon.Ortho.mix x y u)) =
      mix3 (coords (move d R (Front.flat d R) x)) (coords (move d R (Front.flat d R) y)) u := by
  apply H.sectionFrame.basis.injective
  rw [SaddlePolygon.Ortho.basis_mix]
  exact H.slice.affine x y u

include H in
theorem carried {B : Set SaddlePolygon.Point} {C : Set Point}
    (M : Build.Motion)
    (image : ∀ y, y ∈ C ↔ ∃ x ∈ B, M.f (coords (move d R (Front.flat d R) x)) = y)
    {x : SaddlePolygon.Point} (hx : x ∈ interior B) :
    M.f (coords (move d R (Front.flat d R) x)) ∈ relativeInterior C := by
  apply inside_image (fun x => M.f (coords (move d R (Front.flat d R) x)))
    ((read H) ∘ M.f.symm) _ ((read_cont H).comp M.f.symm.continuous) _ image hx
  · intro p q u
    rw [mix_flat H]
    exact (SaddleShell.Placement.ofRigid M.f M.f.continuous M.rigid).affine _ _ _
  · intro p
    rw [Function.comp_apply,Homeomorph.symm_apply_apply,read_flat]

end Inside

theorem site_inside (A : Z.Joints S) (b : Blade I) {x : SaddlePolygon.Point}
    (hx : x ∈ interior (Front.blade Z S b)) :
    site A (.inr b) x ∈ relativeInterior (A.build.panel (.inr b)).front := by
  rcases b with l|k
  · refine Inside.carried (B := Front.blade Z S (.inl l))
      (C := (A.build.panel (.inr (.inl l))).front)
      (Front.soundL Z S l) (Z.transport A.get (.inr (.inl l))) ?_ hx
    exact A.start_front (.inr (.inl l))
  · refine Inside.carried (B := Front.blade Z S (.inr k))
      (C := (A.build.panel (.inr (.inr k))).front)
      (Front.soundR Z S k) (Z.transport A.get (.inr (.inr k))) ?_ hx
    exact A.start_front (.inr (.inr k))

#print axioms site_inside
end FreeNet.Distributed.Twelve.Hinge
