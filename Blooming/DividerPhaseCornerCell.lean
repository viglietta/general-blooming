import DividerMotionIncidence
import DividerMotionDrawing

noncomputable section
namespace SaddleShell.DividerMotion
open Set
variable {μ t : ℝ} {A : Plate μ t} {P Q Z : Point}

namespace Plate

def splitAt (A : Plate μ t) (Z : Point) :=
  ∃ P ∈ A.volume, ∃ Q ∈ A.volume, ∃ u ∈ Ioo (0:ℝ) 1, mix3 P Q u = Z ∧ ¬ (P = Z ∧ Q = Z)

variable (S : Panel.Sized A.K μ t)

include S in
theorem no_pair (h : A.splitAt (A.physical P)) (z : P.2.2 = 0 ∨ P.2.2 = 1)
    {i j : A.Edge} (hi : OnSide A.K i P.1 P.2.1 P.2.2)
    (hj : OnSide A.K j P.1 P.2.1 P.2.2) : i = j := by
  by_contra ne
  let M := A.model S A.F.corners
  obtain ⟨s,hs,e⟩ := M.on_edge i (P := P) hi
  have m : M.A.endpoint i j s := by
    apply M.A.edge_meets M.F ne hs hi.1.1
    have a := congrArg Prod.fst e
    have b := congrArg (fun U : Point => U.2.1) e
    change P.2.1 = (M.A.edge i s P.2.2).2.1 at b
    rw [← a,← b]
    exact hj.2
  have v : s = 0 ∨ s = 1 := m.imp And.right And.right
  have eq : A.physical P = M.mark i s P.2.2 := congrArg M.physical e
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,u,hu,he,hn⟩ := h
  apply hn
  rw [eq]
  exact M.extreme i v z hx hy hu (he.trans eq)

theorem exposed {l : A.Face} (h : A.physical P ∈ l.polygon) :
    ((P.2.2 = 0 ∨ P.2.2 = 1) ∧ l = A.deck P) ∨
      ∃ k, 0 < (A.K k).shift ∧ OnSide A.K k P.1 P.2.1 P.2.2 ∧ l = A.wrap k := by
  obtain ⟨Q,hq,he⟩ := h
  obtain rfl := A.physical_inj he
  cases l with
  | front =>
    have z : Q.2.2 = 0 := hq.2
    exact .inl ⟨.inl z,by rw [deck,ite_eq_left z]⟩
  | back =>
    have z : Q.2.2 = 1 := hq.2
    exact .inl ⟨.inr z,by rw [deck,ite_eq_right (z.trans_ne one_ne_zero)]⟩
  | strip k h => exact .inr ⟨k,h,hq,by simp only [wrap,h,↓reduceDIte]⟩

include S in
theorem at_most_two (h : A.splitAt (A.physical P)) :
    ∃ a b : A.Face, ∀ l : A.Face, A.physical P ∈ l.polygon → l = a ∨ l = b := by
  by_cases hF : ∃ i, OnSide A.K i P.1 P.2.1 P.2.2
  · obtain ⟨i,hi⟩ := hF
    obtain ⟨j,hj⟩ := (A.model S A.F.corners).other_side i (P := P) hi
    by_cases z : P.2.2 = 0 ∨ P.2.2 = 1
    · refine ⟨A.deck P,A.wrap i,fun l hl => ?_⟩
      rcases exposed hl with f|⟨k,_,hk,v⟩
      · exact .inl f.2
      exact .inr (v.trans (congrArg A.wrap (no_pair S h z hk hi)))
    refine ⟨A.wrap i,A.wrap j,fun l hl => ?_⟩
    obtain ⟨k,_,hk,v⟩ := (exposed hl).resolve_left (fun f => z f.1)
    by_cases e : i = k
    · exact .inl (e.symm ▸ v)
    exact .inr (v.trans (congrArg A.wrap (hj k e hk)))
  refine ⟨A.deck P,.front,fun _ hl => .inl ?_⟩
  exact ((exposed hl).resolve_right (fun ⟨j,_,hj,_⟩ => hF ⟨j,hj⟩)).2

include S in
theorem at_most_one (h : A.splitAt (A.physical P)) {i : A.Edge}
    (hi : OnSide A.K i P.1 P.2.1 P.2.2) (neg : (A.K i).shift ≤ 0) :
    ∃ a : A.Face, ∀ l : A.Face, A.physical P ∈ l.polygon → l = a := by
  by_cases z : P.2.2 = 0 ∨ P.2.2 = 1
  · refine ⟨A.deck P,fun _ hl => ?_⟩
    rcases exposed hl with f|⟨k,p,hk,_⟩
    · exact f.2
    exact (neg.not_gt ((no_pair S h z hk hi) ▸ p)).elim
  obtain ⟨j,hj⟩ := (A.model S A.F.corners).other_side i (P := P) hi
  refine ⟨A.wrap j,fun _ hl => ?_⟩
  obtain ⟨k,p,hk,v⟩ := (exposed hl).resolve_left (fun f => z f.1)
  exact v.trans (congrArg A.wrap (hj k (by rintro rfl; exact neg.not_gt p) hk))

#print axioms at_most_two
#print axioms at_most_one
end Plate
end SaddleShell.DividerMotion
