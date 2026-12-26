import StripSwingFile
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source (explicit_scale wire sourceBits sourceRadius)
open SaddleShell SaddleShell.DividerMotion
open SaddleMount.Strip.Positive (Setup)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j k : ℕ} {ε M : ℝ}

open SaddleMount.EffectivePlane (Plane residual lift)
open SaddleMount.ExplicitNormal (dot)
namespace Pattern
variable {P : Pattern J} {μ η δ : ℝ}
  (g : P.assembly.blueprint.Good μ η δ)

open Coating
open Paired (Key bit)
variable {i : Tile J} {f : (g.plate i).Face}

abbrev Label := Σ i : Tile J, (g.plate i).Face

theorem free_index {e : (g.plate i).Edge} :
    0 < ((g.plate i).K e).shift ↔ Free J i (P.index i e).val :=
  (g.positive i e).trans free_iff

def edgeIndex (i : Tile J) :
    RimIndex J i ≃ {e : (g.plate i).Edge // 0 < ((g.plate i).K e).shift} where
  toFun x := ⟨(P.index i).symm x.val, (free_index g).mpr (by rw [Equiv.apply_symm_apply];exact x.property)⟩
  invFun x := ⟨P.index i x.val,(free_index g).mp x.property⟩
  left_inv x := Subtype.ext ((P.index i).apply_symm_apply _)
  right_inv x := Subtype.ext ((P.index i).symm_apply_apply _)

def unwrap : Name J → Label g
  | .inl (false,i) => ⟨i,.front⟩
  | .inl (true,i) => ⟨i,.back⟩
  | .inr ⟨i,e⟩ => ⟨i,.strip ((edgeIndex g i) e).val ((edgeIndex g i) e).property⟩

def wrap : Label g → Name J
  | ⟨i,.front⟩ => .inl (false,i)
  | ⟨i,.back⟩ => .inl (true,i)
  | ⟨i,.strip e h⟩ => .inr ⟨i,(edgeIndex g i).symm ⟨e,h⟩⟩

def order : Name J ≃ Label g where
  toFun := unwrap g
  invFun := wrap g
  left_inv := by
    rintro (⟨(_|_),i⟩|⟨i,e⟩)
    · rfl
    · rfl
    exact congrArg (fun u : RimIndex J i => (Sum.inr ⟨i,u⟩ : Name J))
      ((edgeIndex g i).symm_apply_apply e)
  right_inv := by
    rintro ⟨i,(_|_|⟨e,h⟩)⟩
    · rfl
    · rfl
    let f := fun v : {e : (g.plate i).Edge // 0 < ((g.plate i).K e).shift} =>
      (⟨i,.strip v.val v.property⟩ : Label g)
    exact congrArg f ((edgeIndex g i).apply_symm_apply ⟨e,h⟩)

#print axioms order
end Pattern
end PairedInteger.Strip.Topology
end
