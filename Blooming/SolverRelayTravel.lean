import SolverRelayChain

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set
open Param Param.Address SingleCut
open scoped Classical
noncomputable section

variable {X : Type} {D : Data X} {d : Sweeps D} {a : Live D}

def travel (d : Sweeps D) (a : Live D) (x y : SpaceAt a) :=
  ∃ i j : Port d a, both d a i j ∧ point d a i = x ∧ point d a j = y ∧ Reach (link d a) i j

def present (d : Sweeps D) (a : Live D) (x : SpaceAt a) :=
  ∃ i : Port d a, allowed (d a) i ∧ point d a i = x

variable {x y z : SpaceAt a}

theorem travel.left (h : travel d a x y) : present d a x := by
  obtain ⟨i,_,b,e,_⟩ := h
  exact ⟨i,b.1,e⟩

theorem travel.right (h : travel d a x y) : present d a y := by
  obtain ⟨_,j,b,_,e,_⟩ := h
  exact ⟨j,b.2,e⟩

theorem travel.trans (p : travel d a x y) (q : travel d a y z) : travel d a x z := by
  obtain ⟨i,j,hi,ex,ey,l⟩ := p
  obtain ⟨k,m,hk,ey',ez,r⟩ := q
  exact ⟨i,m,⟨hi.1,hk.2⟩,ex,ez,l.trans (.step (straight _ _
    (.inr ⟨⟨hi.2,hk.1⟩,ey.trans ey'.symm⟩)) r)⟩

theorem cross.travel (p : cross d a x y) : travel d a x y := by
  obtain ⟨i,j,b,ex,ey,l⟩ := p
  exact ⟨i,j,b,ex,ey,Reach.lift id (fun e => .single (straight _ _ e)) l⟩

theorem cross.reverse (p : cross d a x y) : cross d a y x := by
  obtain ⟨i,j,b,ex,ey,l⟩ := p
  refine ⟨j,i,⟨b.2,b.1⟩,ey,ex,l.reverse ?_⟩
  rintro i j (eq|⟨ok,eq⟩)
  · exact .inl eq.symm
  · exact .inr ⟨⟨ok.2,ok.1⟩,eq.symm⟩

theorem present.cross (p : present d a x) : cross d a x x := by
  obtain ⟨i,h,e⟩ := p
  exact ⟨i,i,⟨h,h⟩,e,e,.refl _⟩

theorem travel.done (p : travel d a a.val.z a.val.w) : accepts d a.val = true := by
  obtain ⟨i,j,b,ex,ey,l⟩ := p
  have s : allowed (d a) (src d a) := slot_ok _ (.inl false) false
  have t : allowed (d a) (dst d a) := slot_ok _ (.inl true) false
  have lft : direct d a (src d a) i := .inr ⟨⟨s,b.1⟩,(start (d a)).trans ex.symm⟩
  have rgt : direct d a j (dst d a) := .inr ⟨⟨b.2,t⟩,ey.trans (goal (d a)).symm⟩
  exact (rule d a).mpr (.step (straight _ _ lft) (l.trans (.single (straight _ _ rgt))))

#print axioms travel.done
end
end Bridge.Workspace.Relay
