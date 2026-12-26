import SectionBasis

noncomputable section
namespace SaddleKin.Frame
open Real

variable (F : Frame)
theorem scalar (a b : V) (u : ℝ) : dot a (sm u b) = u*dot a b := by
  simp only [dot,sm]
  ring

theorem component_turn (d v p : V) (r : ℝ) (hv : dot v d = 0) :
    dot v (sub (turn d F.origin r p) F.origin) =
    dot v (sub p F.origin)*C d r + dot v (cross d (sub p F.origin))*U d r := by
  have h := read_turn (l := -dot v F.origin) p r hv (add_neg_cancel _)
  have aux (w : V) : dot v (sub w F.origin) = dot v w + -dot v F.origin := by
    simp only [dot,sub]
    ring
  rw [aux,aux,h]

theorem along (d p : V) (r : ℝ) {u : ℝ} (h : d = sm u F.z) :
    dot F.z (sub (turn d F.origin r p) F.origin) = dot F.z (sub p F.origin) := by
  unfold turn transform
  generalize U d r = a
  generalize B d r = b
  rw [h]
  simp only [dot,sub,add,sm,cross]
  ring

theorem vector_triple (a b c : V) :
    dot (cross a b) (cross b c) = dot a b * dot b c - sq b * dot a c := by
  simp only [dot,sq,cross]
  ring

theorem section_turn (d : V) (h : d = sm (√(sq d)) F.z) (p : V) (r : ℝ)
    (hp : 0 < sq d) :
    F.localize (turn d F.origin r p) =
      SaddleShell.turn 0 0 (2*arctan (√(sq d)*r)) (F.localize p) := by
  have hx : dot F.x d = 0 := by rw [h,scalar,F.xz,mul_zero]
  have hy : dot F.y d = 0 := by rw [h,scalar,F.orth,mul_zero]
  have ex (q : V) : dot F.x (cross d q) = -√(sq d)*dot F.y q := by
    have a : cross d q = sm (√(sq d)) (cross F.z q) := by
      conv => lhs; rw [h]
      ext <;> simp only [cross,sm] <;> ring
    rw [a,scalar,x,vector_triple,F.orth,F.sz]
    ring
  have ey (q : V) : dot F.y (cross d q) = √(sq d)*dot F.x q := by
    conv => lhs; rw [h]
    simp only [x,dot,cross,sm]
    ring
  simp only [localize,SaddleShell.turn,sub_zero,zero_add,
    (turn_phase d r hp).1,(turn_phase d r hp).2,F.component_turn d _ p r hx,
    F.component_turn d _ p r hy,F.along d p r h,ex,ey,Prod.mk.injEq]
  refine ⟨?_,?_,trivial⟩ <;> ring

theorem compose (a b : ℝ) (p : Pt) :
    SaddleShell.turn 0 0 b (SaddleShell.turn 0 0 a p) =
      SaddleShell.turn 0 0 (a+b) p := by
  simp only [SaddleShell.turn,sin_add,cos_add,Prod.mk.injEq]
  refine ⟨?_,?_,trivial⟩ <;> ring

theorem compare (d : V) (h : d = sm (√(sq d)) F.z) (p : V) (r s c : ℝ)
    (hp : 0 < sq d) :
    SaddleShell.turn 0 0 (angle d c s - angle d c r)
        (F.basis (coords (turn d F.origin r p))) =
      F.basis (coords (turn d F.origin s p)) := by
  change SaddleShell.turn 0 0 _ (F.localize (turn d F.origin r p)) = F.localize (turn d F.origin s p)
  rw [F.section_turn d h p r hp,F.section_turn d h p s hp,compose]
  congr 1
  unfold angle
  ring

end SaddleKin.Frame
