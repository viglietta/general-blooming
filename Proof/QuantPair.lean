import QuantMeet

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane

def Acc (k : ℕ) (s : Boundary) (q : Quad) : Prop :=
  err (lift s.a) q.a ≤ step k ^ 2 ∧ err (lift s.b) q.b ≤ step k ^ 2 ∧
  err (lift s.c) q.c ≤ step k ^ 2 ∧ err (lift s.d) q.d ≤ step k ^ 2 ∧ s.Valid

def Joint (d m : ℕ) (q : Quad) (x y : R) : Prop :=
  Geometry d m q.a q.b q.c q.d x ∧ Geometry d m q.c q.d x x y

def cost (d m : ℕ) := 4*d + 2*m + 20

variable {k K d m : ℕ} {s : Boundary} {q : Quad} {x y : R}

theorem Acc.lower (a : Acc K s q) (h : k ≤ K) : Acc k s q :=
  ⟨a.1.trans (step2_down h),a.2.1.trans (step2_down h),a.2.2.1.trans (step2_down h),
    a.2.2.2.1.trans (step2_down h),a.2.2.2.2⟩

theorem point_close {u v : R} {ε : ℝ} (h : err u v ≤ step k ^ 2) (e : step k < ε) :
    dist u v < ε := by
  have b := sq_le_sq.mp ((error_dist u v).trans h)
  rw [abs_of_nonneg dist_nonneg,abs_of_pos (step_pos _)] at b
  exact b.trans_lt e

theorem pair_point (g : Joint d m q x y) (a : Acc (k+cost d m) s q) :
    ∃ z : Request, z.Small (k+cost d m) ∧ Certified s z ∧
      err (lift (front s z).point) x ≤ step k ^ 2 ∧
      err (lift (back s z).point) y ≤ step k ^ 2 ∧
      Acc k (childA s z) (q.left x y) ∧ Acc k (childB s z) (q.right x y) := by
  have a₁ := a.lower (k:=need (need k d m) d m) (by unfold need edgeBits cost; omega)
  have a₂ := a.lower (k:=need k d m) (by unfold need edgeBits cost; omega)
  have a₃ := a.lower (k:=k) (by omega)
  obtain ⟨p,t,r,w,v⟩ := a₁
  obtain ⟨f,l,j,bf,bl,bj,u,h⟩ := solve_point g.1 p t r w v.front v.left v.right
  let F := threePlanes s.a s.b s.c s.d s.ab s.ac s.bd f l j
  have ca : Seed s.c F.point F.left.1 :=
    (join (x:=l) v.left (Triple.hits u).2.1).last
  have db : Seed s.d F.point F.right.1 :=
    (join (x:=j) v.right (Triple.hits u).2.2).last
  obtain ⟨b,i,o,bb,bi,bo,e,pb⟩ := solve_point g.2 a₂.2.2.1 a₂.2.2.2.1 h h v.back ca db
  let z : Request := ⟨f,l,j,b,i,o⟩
  have ok : Certified s z := advance s z v u e
  have h₁ : requestBits (need k d m) d m ≤ k+cost d m := by
    unfold requestBits need edgeBits cost
    omega
  have h₂ : requestBits k d m ≤ k+cost d m := by unfold requestBits cost; omega
  have sz : z.Small (k+cost d m) :=
    ⟨bf.mono h₁,bl.mono h₁,bj.mono h₁,bb.mono h₂,bi.mono h₂,bo.mono h₂⟩
  have pf := h.trans (step2_down (show k ≤ need k d m by unfold need edgeBits; omega))
  exact ⟨z,sz,ok,pf,pb,⟨a₃.1,pf,a₃.2.2.1,pb,ok.nextA⟩,
    ⟨a₃.2.1,pf,a₃.2.2.2.1,pb,ok.nextB⟩⟩

#print axioms pair_point
end SaddleMount.TrianglePair.Approx.Quant
end
