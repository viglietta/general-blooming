import SolverShellShiftPolynomial
import SolverShellShiftLaunch
import FiniteDrawing

noncomputable section
namespace FiniteDrawing.FiniteZero.Minimum.RationalCost
variable {ι κ : Type} {d m : ℕ} {F : (ι → ℝ) → ℝ}

theorem rename (f : RationalCost d m F) (u : ι → κ) :
    RationalCost d m (fun z => F (z ∘ u)) := by
  obtain ⟨q,hq,p,g⟩ := f
  exact ⟨q,hq,p,g.rename u⟩

end FiniteDrawing.FiniteZero.Minimum.RationalCost

namespace FreeNet.Distributed.Twelve.ShellScale.Local
open FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Minimum
open SaddleShell (Point sqDist)
open scoped Classical
set_option maxHeartbeats 550000

abbrev Input := Fin 9 → ℝ
abbrev PairInput := (Fin 9 ⊕ Fin 9) → ℝ

def VecCost {ι : Type} (d m : ℕ) (X : (ι → ℝ) → Point) : Prop :=
  RationalCost d m (fun u => (X u).1) ∧
  RationalCost d m (fun u => (X u).2.1) ∧
  RationalCost d m (fun u => (X u).2.2)

namespace VecCost
variable {ι κ : Type} {d e m n : ℕ} {X Y : (ι → ℝ) → Point}

theorem rename (x : VecCost d m X) (u : ι → κ) :
    VecCost d m (fun z => X (z ∘ u)) :=
  ⟨x.1.rename u,x.2.1.rename u,x.2.2.rename u⟩

theorem mono (x : VecCost d m X) (u : d ≤ e) (v : m ≤ n) : VecCost e n X :=
  ⟨x.1.mono u v,x.2.1.mono u v,x.2.2.mono u v⟩

theorem distance (x : VecCost d m X) (y : VecCost d m Y) :
    RationalCost (d*2) (12*m+8) (fun z => sqDist (X z) (Y z)) := by
  have f := ((x.1.sub y.1).pow 2).add ((x.2.1.sub y.2.1).pow 2)
  exact (f.add ((x.2.2.sub y.2.2).pow 2)).mono le_rfl (by omega)
end VecCost

def Chart (m : ℕ) (S : Set Point) (P : Point) : Prop :=
  ∃ (X : Input → Point) (f : Input → ℝ), VecCost 5 m X ∧ RationalCost 10 m f ∧
    (∀ z, 0 ≤ f z) ∧ (∀ z, f z = 0 → X z ∈ S) ∧
    ∃ w, (∀ i, |w i| ≤ 16) ∧ f w = 0 ∧ X w = P

def gapBits (m : ℕ) := RationalCost.exponent 18 10 (14*m+10) 13

theorem bounded {ι : Type} [Fintype ι] (card : Fintype.card ι = 18)
    (y : ι → ℝ) (h : ∀ i, |y i| ≤ 16) : penalty 0 y ≤ (2:ℝ)^13 := by
  have a (i) : (y i)^2 ≤ (16:ℝ)^2 := by
    rw [sq_le_sq,abs_of_pos (by norm_num : (0:ℝ) < 16)]
    exact h i
  change (∑ i, y i ^ 2) ≤ (2:ℝ)^13
  apply (Finset.sum_le_sum (fun i _ => a i)).trans
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
  norm_num

theorem gap {m : ℕ} {S T : Set Point} {P Q : Point}
    (p : Chart m S P) (q : Chart m T Q)
    (apart : ∀ A ∈ S, ∀ B ∈ T, A ≠ B) :
    (tiny (gapBits m))^2 ≤ sqDist P Q := by
  obtain ⟨X,f,cx,cf,nf,sf,x,bx,fx,px⟩ := p
  obtain ⟨Y,g,cy,cg,ng,sg,y,by',gy,qy⟩ := q
  let a (z : PairInput) := z ∘ Sum.inl
  let b (z : PairInput) := z ∘ Sum.inr
  let u (z : PairInput) := sqDist (X (a z)) (Y (b z))
  let F (z : PairInput) := u z + f (a z) + g (b z)
  have cu : RationalCost 10 (12*m+8) u :=
    (cx.rename (Sum.inl : Fin 9 → Fin 9 ⊕ Fin 9)).distance (cy.rename Sum.inr)
  have c : RationalCost 10 (14*m+10) F :=
    ((cu.add (cf.rename Sum.inl)).add (cg.rename Sum.inr)).mono le_rfl (by omega)
  have nn (z : PairInput) : 0 ≤ u z := by unfold u sqDist; positivity
  have pos (z : PairInput) : 0 < F z := by
    by_contra! bad
    unfold F at bad
    have hz := nn z
    have hf := nf (a z)
    have hg := ng (b z)
    exact apart _ (sf (a z) (by linarith only [bad,hz,hf,hg])) _
      (sg (b z) (by linarith only [bad,hz,hf,hg]))
      (FiniteDrawing.equal (show u z = 0 by linarith only [bad,hz,hf,hg]))
  let w : PairInput := Sum.elim x y
  have small : ∀ i, |w i| ≤ 16 := by
    rintro (i|i)
    · exact bx i
    exact by' i
  have card : Fintype.card (Fin 9 ⊕ Fin 9) = 18 := by
    rw [Fintype.card_sum,Fintype.card_fin]
  have l := c.lower (fun z => (pos z).le) 13 (fun z _ => pos z) w (bounded card _ small)
  have e : F w = sqDist P Q := by
    change sqDist (X x) (Y y) + f x + g y = sqDist P Q
    rw [fx,gy,px,qy,add_zero,add_zero]
  rw [e,card] at l
  have h : tiny (gapBits m) ≤ sqDist P Q := l
  rw [sq]
  exact (mul_le_of_le_one_right (tiny_pos _).le (tiny_le_one _)).trans h

#print axioms gap
end FreeNet.Distributed.Twelve.ShellScale.Local
