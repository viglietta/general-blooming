import IntegerTriangleUniform
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open SaddleShell FiniteDrawing Set
open TriangleTree.SmallTest TriangleTree.SmallTest.Drawing
open Blade.Joint (starts)
open scoped Classical
set_option maxHeartbeats 510000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

structure Frame where
  f : Point ≃ₜ Point
  blend : Fill.Blend f
  k : ℝ
  pos : 0 < k
  sq : ∀ p q, sqDist (f p) (f q) = k * sqDist p q

namespace Frame
variable (U : Frame)

def inv : Frame where
  f := U.f.symm
  k := U.k⁻¹
  pos := inv_pos.mpr U.pos
  blend := by
    intro a b e x y
    apply U.f.injective
    rw [U.blend _ _ e]
    simp only [Homeomorph.apply_symm_apply]
  sq := by
    intro p q
    rw [← div_eq_inv_mul,eq_div_iff U.pos.ne',mul_comm,← U.sq]
    simp only [Homeomorph.apply_symm_apply]

def thenMap (V : Frame) : Frame where
  f := U.f.trans V.f
  k := V.k * U.k
  pos := mul_pos V.pos U.pos
  blend := by
    intro a b e x y
    simp only [Homeomorph.trans_apply,U.blend _ _ e,V.blend _ _ e]
  sq := by
    intro x y
    simp only [Homeomorph.trans_apply,V.sq,U.sq,mul_assoc]

def dilation {c : ℝ} (h : 0 < c) : Frame where
  f :=
    { toFun := fun x => c • x
      invFun := fun x => c⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ h.ne' x
      right_inv := fun x => smul_inv_smul₀ h.ne' x
      continuous_toFun := continuous_id.const_smul c
      continuous_invFun := continuous_id.const_smul c⁻¹ }
  k := c ^ 2
  pos := pow_pos h 2
  sq := FiniteDrawing.dist c
  blend := by
    intro a b _ x y
    change c • (a • x + b • y) = a • c • x + b • c • y
    rw [smul_add,smul_comm c a,smul_comm c b]

variable {α : Type} (D : Data α) {r : ContactPolicy}

def pair (v : Point × Point) := (U.f v.1,U.f v.2)
def rows : Data α := fun i => (D i).image U.pair

theorem first (i : α) : starts (U.rows D) i = U.f '' starts D i := by
  rw [starts,rows,Finset.coe_image,starts,image_image,image_image]
  rfl

theorem last (i : α) : stops (U.rows D) i = U.f '' stops D i := by
  rw [stops,rows,Finset.coe_image,stops,image_image,image_image]
  rfl

theorem body (i : α) : polygon (U.rows D) i = U.f '' polygon D i := by
  change convexHull ℝ (starts (U.rows D) i) = U.f '' convexHull ℝ (starts D i)
  rw [first,U.blend.hull]

theorem flat (i : α) : outline (U.rows D) i = U.f '' outline D i := by
  rw [outline,last,outline,U.blend.hull]

theorem back : U.inv.rows (U.rows D) = D := by
  funext i
  have g : U.inv.pair ∘ U.pair = id := by
    funext x
    simp [pair,inv]
  rw [rows,rows,Finset.image_image,g,Finset.image_id]

theorem solitary {p : Point} {i : α} (h : single (U.rows D) (U.f p) i) :
    single D p i := fun j a => h j (by rw [body]; exact mem_image_of_mem _ a)

def carry (M : Motion D r) : Motion (U.rows D) r where
  send i p t := U.f (M.send i (U.f.symm p) t)
  continuous := by
    intro i p h
    rw [body] at h
    obtain ⟨x,hx,rfl⟩ := h
    simp only [Homeomorph.symm_apply_apply]
    exact U.f.continuous.comp (M.continuous _ _ hx)
  start := by
    intro i p h
    rw [body] at h
    obtain ⟨x,hx,rfl⟩ := h
    rw [Homeomorph.symm_apply_apply,M.start _ _ hx]
  finish := by
    intro i p h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    simp only [pair,Homeomorph.symm_apply_apply,M.finish _ _ hx]
  rigid := by
    intro i p h q k t ht
    rw [body] at h k
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨y,hy,rfl⟩ := k
    rw [U.sq,U.sq,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,M.rigid _ _ hx _ hy t ht]
  retains := by
    intro i j p h k e t ht
    rw [body] at h k
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨y,hy,g⟩ := k
    have a := U.f.injective g
    subst y
    rw [Homeomorph.symm_apply_apply] at e ⊢
    rw [M.retains _ _ _ hx hy (U.f.injective e) t ht]
  safe := by
    intro i j p h q k t ht e
    rw [body] at h k
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨y,hy,rfl⟩ := k
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at e
    have a := M.safe _ _ _ hx _ hy t ht (U.f.injective e)
    cases r with
    | original => exact congrArg U.f a
    | openFaces => exact fun l m => a (U.solitary D l) (U.solitary D m)

theorem push {s : Bool} : ExplicitFile.feasible D r s → ExplicitFile.feasible (U.rows D) r s := by
  rintro ⟨M,h⟩
  refine ⟨U.carry D M,?_⟩
  intro a i j p b q c t ht v
  rw [body] at b c
  obtain ⟨x,hx,rfl⟩ := b
  obtain ⟨y,hy,rfl⟩ := c
  simpa only [carry,Homeomorph.symm_apply_apply,U.f.injective.eq_iff] using h a i j x hx y hy t ht v

theorem equivalent (r : ContactPolicy) (s : Bool) :
    ExplicitFile.feasible (U.rows D) r s ↔ ExplicitFile.feasible D r s := by
  refine ⟨fun h => ?_,U.push D⟩
  have e := U.inv.push _ h
  rwa [back] at e

end Frame
end TriangleTree.Book.Jacket.Repaired
end
