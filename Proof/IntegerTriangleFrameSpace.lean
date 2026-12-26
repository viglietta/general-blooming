import IntegerTriangleFrame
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

namespace Frame
open TriangleTree.Deform
open FanSample.Deck (vertices)
variable (U : Frame)

theorem rep (p : Point) :
    U.f p = Deform.affine (U.f 0) (U.f (1,0,0)) (U.f (0,1,0)) (U.f (0,0,1)) p := by
  let L := fun x => U.f x - U.f 0
  have add (x y : Point) : L (x + y) = L x + L y := by
    have e : (1/2 : ℝ) • (x+y) + (1/2 : ℝ) • (0:Point) = (1/2 : ℝ) • x + (1/2 : ℝ) • y := by
      rw [smul_zero,add_zero,smul_add]
    have z := congrArg U.f e
    rw [U.blend _ _ (by norm_num),U.blend _ _ (by norm_num)] at z
    have w := congrArg (fun t : Point => (2 : ℝ) • t) z
    simp only [smul_add,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at w
    unfold L
    rw [show U.f (x+y) = U.f x + U.f y - U.f 0 from eq_sub_of_add_eq w]
    abel
  have sm (a : ℝ) (x : Point) : L (a • x) = a • L x := by
    have e := U.blend a (1-a) (by ring) x 0
    rw [smul_zero,add_zero,sub_smul,one_smul] at e
    unfold L
    rw [e,smul_sub]
    abel
  have h : p.1 • ((1,0,0) : Point) + p.2.1 • ((0,1,0) : Point) + p.2.2 • ((0,0,1) : Point) = p := by
    ext <;> simp
  have z := congrArg L h
  simp only [add,sm] at z
  change U.f p = U.f 0 + (p.1 • L (1,0,0) + p.2.1 • L (0,1,0) + p.2.2 • L (0,0,1))
  rw [z]
  exact (add_sub_cancel _ _).symm.trans (by unfold L; abel)

theorem volume_preserved {p q x y : Point} (w : Deform.orient p q x y ≠ 0) :
    Deform.orient (U.f p) (U.f q) (U.f x) (U.f y) ≠ 0 := by
  intro eq
  apply w
  have h (z : Point) : z = Deform.affine (U.inv.f 0) (U.inv.f (1,0,0))
      (U.inv.f (0,1,0)) (U.inv.f (0,0,1)) (U.f z) :=
    (U.f.symm_apply_apply z).symm.trans (U.inv.rep (U.f z))
  rw [h p,h q,h x,h y,oriented,eq,mul_zero]

theorem mix (p q : Point) (u : ℝ) : U.f (mix3 p q u) = mix3 (U.f p) (U.f q) u :=
  U.blend (1-u) u (by ring) p q

def moved (P : Placement) : Placement where
  f := U.f ∘ P.f ∘ U.f.symm
  cont := U.f.continuous.comp (P.cont.comp U.f.symm.continuous)
  rigid := by
    intro x y
    simp only [Function.comp_apply,U.sq,P.rigid]
    rw [← U.sq,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  affine := by
    intro x y u
    have g : U.f.symm (mix3 x y u) = mix3 (U.f.symm x) (U.f.symm y) u := U.inv.mix _ _ _
    simp only [Function.comp_apply,g,P.affine,U.mix]

def transform (x : Face) : Face := ⟨U.f x.apex,U.f x.lo,U.f x.hi⟩

theorem corners (x : Face) : vertices (U.transform x) = U.f '' vertices x := by
  simp [transform,vertices]

theorem proper {x : Face} (h : 0 < Spine.size x) : 0 < Spine.size (U.transform x) := by
  have e (a : Face) :
      Spine.size a = sqDist a.lo a.hi * sqDist a.apex a.hi -
      ((sqDist a.lo a.hi + sqDist a.apex a.hi - sqDist a.lo a.apex)/2)^2 := by
    have z : Spine.ip (Spine.edge a) (Spine.radial a) =
        (sqDist a.lo a.hi + sqDist a.apex a.hi - sqDist a.lo a.apex)/2 := by
      simp only [Spine.ip,Spine.edge,Spine.radial,sqDist,Prod.fst_sub,Prod.snd_sub]
      ring
    rw [Spine.size,Spine.lagrange,z]
    simp only [Spine.sq,Spine.ip,Spine.edge,Spine.radial,sqDist,Prod.fst_sub,Prod.snd_sub,pow_two]
  have k : Spine.size (U.transform x) = U.k^2 * Spine.size x := by
    simp only [e,transform,U.sq]
    ring
  rw [k]
  exact mul_pos (pow_pos U.pos _) h

end Frame
end TriangleTree.Book.Jacket.Repaired
end
