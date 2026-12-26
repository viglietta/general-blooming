import SolverBookHingeTerminal
import SolverBookHingeLand

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open Growth Growth.Cover Output Set
open BridgeMotion
set_option synthInstance.maxHeartbeats 100000

open HingeTurn Real
open TriangleTree.Blade (source source_spec source_cancel)
open Joint (endVal)
namespace Template

variable (M : Template I) (f : M.Fits μ)
open Landing

def door := (M.wrap f).R.K (Spread.link _)

theorem door_shift : (M.door f).shift = μ^10 :=
  Spread.link_shift (orderR I) M.χ μ M.φ

def inspect := Attach.compose (Landing.frame (M.door f))
    (TriangleTree.Blade.Joint.inverse M.R.E)

theorem inspect_x (P : Point) : ((M.inspect f).f P).1 = Track.axial M P := rfl

theorem inspect_y (P : Point) : ((M.inspect f).f P).2.1 = (source M.R.E P).2.2 := rfl

theorem inspect_right (P : Point) :
    (M.inspect f).f (M.R.E.f P) = (Landing.frame (M.door f)).f P := by
  change (Landing.frame (M.door f)).f (source M.R.E (M.R.E.f P)) = _
  rw [source_cancel]

theorem border_shift (k : BorderR I) :
    ((M.wrap f).R.K (Border.right k)).shift = μ^10 := by
  have z := (Border.right_iff (orderR I) (Border.right k)).mpr (.inr ⟨k,rfl⟩)
  change Spread.right (orderR I) M.χ μ M.φ (Border.right k) = _
  rw [Spread.right,paint_free _ _ _ z,show sign false = 1 from rfl,one_mul]

variable {M f} {P : Point} {x : Option (BorderR I)} {z : ℝ}

theorem right_pass (h : (M.port f (.right x)).Released z P) :
    pass (M.wrap f).R (Spread.link _) ((M.inspect f).f (M.R.E.f P)) := by
  rw [M.inspect_right]
  obtain ⟨X,v,rfl⟩ := h.issued
  cases x with
  | none =>
    change Part (M.wrap f).R.K (some (Spread.link _)) μ X none at v
    change pass _ _ ((Landing.frame (M.door f)).f (SaddleShell.placed (thickness μ) X))
    rcases v with ⟨w,l|l⟩|⟨i,k,v⟩
    · left
      have u : line (M.door f) X ≤ (M.door f).shift*X.2.2 := other w _
      rw [l,mul_zero] at u
      exact ⟨show X.2.2*thickness μ = 0 by rw [l,zero_mul],.inl u⟩
    · right; left
      have u : line (M.door f) X ≤ (M.door f).shift*X.2.2 := other w _
      rw [l,mul_one,M.door_shift] at u
      exact ⟨show X.2.2*thickness μ = _ by rw [l,one_mul],u⟩
    cases k
    exact .inr (.inr ⟨X,v,rfl⟩)
  | some k =>
    change Part (M.wrap f).R.K (some (Spread.link _)) μ X (some (false,Border.right k)) at v
    left
    exact ⟨show X.2.2*0*thickness μ = 0 from by ring,
      .inr ⟨Border.right k,X,(Bay.away_link k).symm,M.border_shift f k,v.1,rfl⟩⟩

namespace Track
variable {D : Track I}

theorem Parallel.permission (a : Parallel D M f) {i : Bay I} (h : (M.port f i).Released z P) :
    pass (M.wrap f).R (Spread.link _) ((M.inspect f).f ((D.pose M f z i).f P)) := by
  by_cases y : ∃ v, i = .right v
  · obtain ⟨v,rfl⟩ := y
    exact right_pass h
  have upper := a.others h (not_exists.mp y)
  have r : ((M.inspect f).f ((D.pose M f z i).f P)).1 ≤ 0 := upper
  have w := a.depth i h.level
  have b : (M.port f i).B = none := by
    cases i with
    | right v => exact (y ⟨v,rfl⟩).elim
    | _ => rfl
  rcases Station.binary h b with e|e
  · subst z
    rw [zero_mul] at w
    exact .inl ⟨w,.inl r⟩
  subst z
  rw [one_mul] at w
  exact .inr (.inl ⟨w,r.trans (pow_pos f.seam.small.1 _).le⟩)

#print axioms right_pass
#print axioms Parallel.permission
end Track
end Template
end TriangleTree.Book.Jacket
