import ShellNet

namespace SaddleShell
noncomputable section
namespace Crease

def sub3 (P Q : Point) : Point := (P.1-Q.1,P.2.1-Q.2.1,P.2.2-Q.2.2)
def dot3 (P Q : Point) : ℝ := P.1*Q.1+P.2.1*Q.2.1+P.2.2*Q.2.2

theorem polarization (P Q R : Point) :
    2*dot3 (sub3 P R) (sub3 Q R) = sqDist P R + sqDist Q R - sqDist P Q := by
  simp only [dot3,sub3,sqDist]
  ring

theorem gram (A B C : Point) :
    (volume A B C)^2 =
      dot3 A A*dot3 B B*dot3 C C + 2*dot3 A B*dot3 A C*dot3 B C -
      dot3 A A*(dot3 B C)^2-dot3 B B*(dot3 A C)^2-dot3 C C*(dot3 A B)^2 := by
  unfold volume dot3
  ring

theorem basis_test {A B C P Q : Point} (hv : volume A B C ≠ 0)
    (ha : dot3 A (sub3 P Q) = 0) (hb : dot3 B (sub3 P Q) = 0)
    (hc : dot3 C (sub3 P Q) = 0) : P = Q := by
  simp only [dot3,sub3] at ha hb hc
  apply Prod.ext
  · apply mul_left_cancel₀ hv
    unfold volume
    linear_combination (B.2.1*C.2.2-B.2.2*C.2.1)*ha+
      (C.2.1*A.2.2-C.2.2*A.2.1)*hb+(A.2.1*B.2.2-A.2.2*B.2.1)*hc
  · apply Prod.ext
    · apply mul_left_cancel₀ hv
      unfold volume
      linear_combination (B.2.2*C.1-B.1*C.2.2)*ha+
        (C.2.2*A.1-C.1*A.2.2)*hb+(A.2.2*B.1-A.1*B.2.2)*hc
    · apply mul_left_cancel₀ hv
      unfold volume
      linear_combination (B.1*C.2.1-B.2.1*C.1)*ha+
        (C.1*A.2.1-C.2.1*A.1)*hb+(A.1*B.2.1-A.2.1*B.1)*hc

theorem dot_diff (A P Q R : Point) :
    dot3 A (sub3 P Q) = dot3 A (sub3 P R)-dot3 A (sub3 Q R) := by
  simp only [dot3,sub3]
  ring

end Crease

open Crease
namespace Placement
variable (E : Placement)

theorem polarized (P Q R : Point) :
    dot3 (sub3 (E.f P) (E.f R)) (sub3 (E.f Q) (E.f R)) = dot3 (sub3 P R) (sub3 Q R) := by
  have hh := polarization (E.f P) (E.f Q) (E.f R)
  rw [E.rigid,E.rigid,E.rigid] at hh
  linarith [polarization P Q R]

theorem onto : Function.Surjective E.f := by
  let O : Point := (0,0,0)
  let A := sub3 (E.f (1,0,0)) (E.f O)
  let B := sub3 (E.f (0,1,0)) (E.f O)
  let C := sub3 (E.f (0,0,1)) (E.f O)
  have hv : volume A B C ≠ 0 := by
    have gram1 : (volume A B C)^2 = 1 := by
      rw [gram]
      simp only [A,B,C,E.polarized]
      norm_num [O,dot3,sub3]
    intro he
    rw [he] at gram1
    norm_num at gram1
  intro P
  let V := sub3 P (E.f O)
  let X : Point := (dot3 A V,dot3 B V,dot3 C V)
  refine ⟨X,basis_test hv ?_ ?_ ?_⟩
  · rw [dot_diff A _ _ (E.f O)]
    unfold A
    rw [E.polarized]
    simp [sub3,dot3,O,X,V,A]
  · rw [dot_diff B _ _ (E.f O)]
    unfold B
    rw [E.polarized]
    simp [sub3,dot3,O,X,V,B]
  · rw [dot_diff C _ _ (E.f O)]
    unfold C
    rw [E.polarized]
    simp [sub3,dot3,O,X,V,C]

end Placement
end
end SaddleShell
