import SolverSampleShellTrichotomy
import CoordStrictMotion

noncomputable section
namespace TriangleTree.SmallTest.Drawing
open SaddleShell (Point)
open FiniteDrawing Relation Set
open Blade.Joint (starts)
open scoped Classical
set_option maxHeartbeats 240000

variable {D : Type} {F : FiniteDrawing.Data D} {i j : D} {p q : Point × Point}

open SaddleShell (Placement ContactPolicy)

variable {policy : ContactPolicy} {P : D → Placement}
    {t : ℝ} {x y : Point}

theorem Follows.last (k : Follows F P) (u : Motion F policy) (h : x ∈ polygon F i) :
    u.send i x 4 = (P i).f x := by
  have a : IsRigid (polygon F i) (fun z => u.send i z 4) :=
    fun _ l _ r => u.rigid i _ l _ r 4 ⟨by norm_num,le_rfl⟩
  have b : IsRigid (polygon F i) (P i).f := fun _ _ _ _ => (P i).rigid _ _
  refine FiniteDrawing.unique (s:=starts F i) a b ?_ x h
  rintro _ ⟨p,m,rfl⟩
  exact (u.finish i p m).trans (k i p m).symm

theorem Genuine.strict_contact (w : Genuine F) (d : i ≠ j)
    (u : Motion F policy) (s : u.Strict)
    (a : x ∈ polygon F i) (b : y ∈ polygon F j)
    (v : t ∈ Set.Ioc (0:ℝ) 4) (e : u.send i x t = u.send j y t) :
    x = y ∧ ((∃ p : Point × Point, p ∈ F i ∧ p ∈ F j ∧
      x = p.1 ∧ ReflTransGen (attached F p) i j) ∨
      (adjacent F i j ∧ ∃ p q : Point × Point, p ∈ F i ∧ p ∈ F j ∧
        q ∈ F i ∧ q ∈ F j ∧ p.1 ≠ q.1 ∧ x ∈ segment ℝ p.1 q.1)) := by
  have z := (s i j x a y b t ⟨v.1.le,v.2⟩ v.1).mp e
  obtain ⟨P,k⟩ := w.rigid
  have g : (P i).f x = (P j).f y := (k.last u a).symm.trans (z.trans (k.last u b))
  have h := w.common k i j a b g
  have l : (P i).f x ∈ outline F i ∩ outline F j :=
    ⟨k.moved _ _ a,g.symm ▸ k.moved _ _ b⟩
  refine ⟨h,?_⟩
  rcases w.contact d with n|⟨p,m,r,q,c⟩|⟨p,q,m,n,o,r,f,_,q',_,c⟩
  · exact (Set.disjoint_left.mp n l.1 l.2).elim
  · rw [q,mem_singleton_iff] at l
    exact .inl ⟨p,m,r,(P i).injective (l.trans (k i p m).symm),c⟩
  refine .inr ⟨c,p,q,m,n,o,r,f,?_⟩
  rw [← q']
  exact ⟨a,h.symm ▸ b⟩

#print axioms Genuine.strict_contact
end TriangleTree.SmallTest.Drawing
