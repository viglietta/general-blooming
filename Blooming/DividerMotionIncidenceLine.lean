import DividerMotionIncidence
import DividerMotionClosed

noncomputable section
namespace SaddleShell.DividerMotion
open Crease Set ActualFaces

namespace JointLine
variable {S T J : Set Point} {P Q U V N M : Point}

def direction (N M : Point) : Point :=
  (N.2.1*M.2.2 - N.2.2*M.2.1, N.2.2*M.1 - N.1*M.2.2, N.1*M.2.1 - N.2.1*M.1)

theorem nonzero_direction (hm : M ≠ 0) (hn : dot3 N P ≠ 0) (he : dot3 M P = 0) :
    volume N M (direction N M) ≠ 0 := by
  intro h
  have a : (direction N M).1^2+(direction N M).2.1^2+(direction N M).2.2^2 = 0 := by
    simp only [volume,direction] at h ⊢
    linear_combination h
  have x : (direction N M).1 = 0 := by nlinarith [sq_nonneg (direction N M).2.1, sq_nonneg (direction N M).2.2]
  have y : (direction N M).2.1 = 0 := by nlinarith [sq_nonneg (direction N M).1, sq_nonneg (direction N M).2.2]
  have z : (direction N M).2.2 = 0 := by nlinarith [sq_nonneg (direction N M).1, sq_nonneg (direction N M).2.1]
  have hvec : M = 0 := by
    simp only [direction] at x y z
    simp only [dot3] at he
    apply Prod.ext
    · change M.1 = 0
      apply mul_left_cancel₀ hn
      simp only [dot3]
      linear_combination N.1*he - P.2.1*z + P.2.2*y
    apply Prod.ext
    · change M.2.1 = 0
      apply mul_left_cancel₀ hn
      simp only [dot3]
      linear_combination N.2.1*he + P.1*z - P.2.2*x
    · change M.2.2 = 0
      apply mul_left_cancel₀ hn
      simp only [dot3]
      linear_combination N.2.2*he - P.1*y + P.2.1*x
  exact hm hvec

theorem on_plane (h : sqDist P U = sqDist P V) :
    sqDist Q U = sqDist Q V ↔ dot3 (sub3 U V) (sub3 Q P) = 0 := by
  simp only [dot3,sub3,sqDist] at *
  constructor <;> intro a <;> linarith

theorem line (hs : PlanarFace S) (ht : PlanarFace T)
    (h : ¬ PlanarFace (S ∪ T)) (hne : (S ∩ T).Nonempty) :
    ∃ D, InjOn (dot3 D) (S ∩ T) := by
  obtain ⟨P,hp,hq⟩ := hne
  obtain ⟨X,Y,xy,s⟩ := hs
  obtain ⟨U,V,uv,t⟩ := ht
  have he : ∃ Q ∈ T, sqDist Q X ≠ sqDist Q Y := by
    by_contra! bad
    apply h
    exact ⟨X,Y,xy,fun Q hm => hm.elim (s Q) (bad Q)⟩
  obtain ⟨Q,hQ,e⟩ := he
  have hm : sub3 U V ≠ 0 := by
    intro heq
    simp only [sub3,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,sub_eq_zero] at heq
    exact uv (Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2))
  have hv := nonzero_direction hm (mt (on_plane (s P hp)).mpr e) ((on_plane (t P hq)).mp (t Q hQ))
  refine ⟨direction (sub3 X Y) (sub3 U V),?_⟩
  intro R hr Z hz heq
  apply basis_test hv
  · exact (on_plane (s Z hz.1)).mp (s R hr.1)
  · exact (on_plane (t Z hz.2)).mp (t R hr.2)
  · simp only [dot3,sub3] at heq ⊢
    linear_combination heq

theorem weighted (D P Q : Point) (u : ℝ) :
    dot3 D (mix3 P Q u) = (1-u)*dot3 D P + u*dot3 D Q := by
  simp only [dot3,mix3]
  ring

theorem endpoints {D : Point} (h : ProperFace S J) (hi : InjOn (dot3 D) J)
    (hp : P ∈ J) (hq : Q ∈ J) (lo : IsMinOn (dot3 D) J P) (up : IsMaxOn (dot3 D) J Q) :
    IsCorner S P ∧ IsCorner S Q := by
  constructor
  · refine ⟨h.1.1 hp,?_⟩
    intro A ha B hb s hs he
    obtain ⟨aa,bb⟩ := h.2.2 A ha B hb s hs (he.symm ▸ hp)
    have eq := weighted D A B s
    rw [he] at eq
    obtain ⟨a,b⟩ := zero_mix (sub_nonneg.mpr (lo aa)) (sub_nonneg.mpr (lo bb)) hs (by linarith)
    exact ⟨hi aa hp (sub_eq_zero.mp a),hi bb hp (sub_eq_zero.mp b)⟩
  · refine ⟨h.1.1 hq,?_⟩
    intro A ha B hb s hs he
    obtain ⟨aa,bb⟩ := h.2.2 A ha B hb s hs (he.symm ▸ hq)
    have eq := weighted D A B s
    rw [he] at eq
    obtain ⟨a,b⟩ := zero_mix (sub_nonneg.mpr (up aa)) (sub_nonneg.mpr (up bb)) hs (by linarith)
    exact ⟨hi aa hq (sub_eq_zero.mp a).symm,hi bb hq (sub_eq_zero.mp b).symm⟩

theorem span {D : Point} (h : Convex ℝ J) (hi : InjOn (dot3 D) J)
    (hp : P ∈ J) (hq : Q ∈ J) (lo : IsMinOn (dot3 D) J P) (up : IsMaxOn (dot3 D) J Q)
    (ne : P ≠ Q) : J = (fun t => mix3 P Q t) '' UnitRange := by
  have lt := lt_of_le_of_ne (lo hq) (mt (hi hp hq) ne)
  have pos := sub_pos.mpr lt
  refine Subset.antisymm ?_ ?_
  · intro Z hz
    let t := (dot3 D Z-dot3 D P)/(dot3 D Q-dot3 D P)
    have ht : t ∈ UnitRange := ⟨div_nonneg (sub_nonneg.mpr (lo hz)) pos.le,
      (div_le_one pos).mpr (sub_le_sub (up hz) le_rfl)⟩
    refine ⟨t,ht,hi (mix_in h hp hq ht) hz ?_⟩
    rw [weighted]
    dsimp only [t]
    field_simp
    ring
  · rintro _ ⟨s,hs,rfl⟩
    exact mix_in h hp hq hs
end JointLine
end SaddleShell.DividerMotion
