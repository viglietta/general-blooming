import SolverSampleShellBall
import SolverSampleShellBeats
import SolverFanBallPosition
import SolverTreeNet

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

abbrev RailEnd (n : ℕ) := Fin (n+1) ⊕ Unit

inductive Dock (L R U V : Type) (m : U → ℕ) (n : V → ℕ) where
  | left : Option L → Dock L R U V m n
  | right : Option R → Dock L R U V m n
  | row : (i : U) → Option (RailEnd (m i)) → Dock L R U V m n
  | col : (i : V) → Option (RailEnd (n i)) → Dock L R U V m n

abbrev Bay (I : SingleCut.Instance k) :=
  Dock (BorderL I) (BorderR I) (A I) (B I) rowTurns colTurns

namespace Bay

def cover : Piece I → Bay I
  | .inl (.inl i) => .row i.1 none
  | .inl (.inr j) => .col j.1 none
  | .inr (.inl _) => .left none
  | .inr (.inr _) => .right none

def outer : Outer I → Bay I
  | .inl (.inl (.inl i)) => .row i.1 (some (.inl i.2))
  | .inl (.inl (.inr j)) => .col j.1 (some (.inl j.2))
  | .inl (.inr (.inl i)) => .row i (some (.inr ()))
  | .inl (.inr (.inr j)) => .col j (some (.inr ()))
  | .inr (.inl i) => .left (some i)
  | .inr (.inr j) => .right (some j)

def ofFace : Skin I → Bay I
  | .inl (.inl (.inl i)) => cover (piece I i)
  | .inl (.inl (.inr _)) => .right none
  | .inl (.inr i) => cover (piece I i)
  | .inr ⟨p,_⟩ => outer p

def strip : Bay I → Option (Outer I)
  | .left u => u.map fun i => .inr (.inl i)
  | .right v => v.map fun j => .inr (.inr j)
  | .row i u => u.map fun p => match p with
    | .inl j => .inl (.inl (.inl ⟨i,j⟩))
    | .inr _ => .inl (.inr (.inl i))
  | .col j v => v.map fun p => match p with
    | .inl i => .inl (.inl (.inr ⟨j,i⟩))
    | .inr _ => .inl (.inr (.inr j))

theorem cover_strip (i : Piece I) : (cover i).strip = none := by
  rcases i with (i|j)|(i|j) <;> rfl

theorem outer_strip (p : Outer I) : (outer p).strip = some p := by
  rcases p with ((i|j)|(i|j))|(i|j) <;> rfl

theorem core_strip (i : Rim.Core (Tag I)) : strip (ofFace (I:=I) (.inl i)) = none := by
  rcases i with (i|j)|i
  · exact cover_strip _
  · rfl
  exact cover_strip _

def hook {n : ℕ} : RailEnd n → Fin (n+2+1)
  | .inl j => Border.turn j
  | .inr _ => Fin.last _

theorem hook_ne {n : ℕ} (x : RailEnd n) : hook x ≠ 0 := by
  apply (Border.fan_iff _).mpr
  cases x with
  | inl j => exact .inr ⟨j,rfl⟩
  | inr u => exact .inl rfl

def station (C : Casing I μ) : Bay I → Station μ
  | .left u => ⟨_,C.L,none,u.map fun i => (kind (orderL I) (Border.left i),Border.left i)⟩
  | .right v => ⟨_,C.R,some (link _),v.map fun j => (false,Border.right j)⟩
  | .row i u => ⟨_,C.rows i,none,u.map fun x => (true,hook x)⟩
  | .col j v => ⟨_,C.cols j,none,v.map fun x => (false,hook x)⟩

#print axioms outer_strip
#print axioms hook_ne
end Bay
end TriangleTree.Book.Jacket
