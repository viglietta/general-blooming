import StripArchiveStrip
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
namespace Pattern.Coating
variable {P : Pattern J} (H : P.Coating k) {μ η δ : ℝ}
  (wd : width μ = rimWidth k) (dp : depth μ = (rimDepth k : ℝ))
  (g : P.assembly.blueprint.Good μ η δ)

open Paired (Key bit)
variable {i : Tile J} {f : (g.plate i).Face}

theorem idle (i : Tile J) (e d v : Fin (sideCount J i)) (b : Bool) :
    H.emit i e v false b = H.emit i d v false b := by
  simp only [emit,initialAt,Bool.false_eq_true,ite_false]

theorem listed (f : (g.plate i).Face) (x : ExplicitFile.Entry) :
    x ∈ H.record (wrap g ⟨i,f⟩) ↔ ∃ q : Key f, H.entry g q = x := by
  cases f
  · change x ∈ H.face false i ↔ _
    rw [face,List.mem_ofFn]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨e,rfl⟩ := (which_first (P:=P) i).2 v
      exact ⟨.front e,(H.idle i _ _ (which (P:=P) i e false) false).trans hv⟩
    rintro ⟨q,rfl⟩
    cases q with
    | front e =>
      exact ⟨which (P:=P) i e false,(H.idle i _ _ (which (P:=P) i e false) false)⟩
  · change x ∈ H.face true i ↔ _
    rw [face,List.mem_ofFn]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨e,rfl⟩ := (which_first (P:=P) i).2 v
      exact ⟨.back e,(H.idle i _ _ (which (P:=P) i e false) true).trans hv⟩
    rintro ⟨q,rfl⟩
    cases q with
    | back e =>
      exact ⟨which (P:=P) i e false,(H.idle i _ _ (which (P:=P) i e false) true)⟩
  · rename_i e l
    change x ∈ H.border i (P.index i e) ↔ _
    rw [H.listed_strip g e l]
    constructor
    · rintro ⟨b,z,f⟩
      exact ⟨.strip e l b z,f⟩
    rintro ⟨q,rfl⟩
    cases q with
    | strip _ _ b z => exact ⟨b,z,rfl⟩

#print axioms listed
end Pattern.Coating
end PairedInteger.Strip.Topology
end
