import StripArchiveAddress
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

theorem fixed (e : (g.plate i).Edge) :
    (g.plate i).fixed = some e ↔ i = Scheme.root J ∧ (P.index i e).val = 0 := by
  by_cases h : i = Scheme.root J
  · subst i
    have r : (g.plate (Scheme.root J)).fixed = some P.assembly.rootEdge :=
      P.assembly.blueprint.fixed_hub
    constructor
    · intro v
      have t : P.assembly.rootEdge = e := Option.some.inj (r.symm.trans v)
      subst e
      exact ⟨rfl,P.assembly.root_index⟩
    intro v
    have u : P.assembly.rootEdge = e :=
      (P.index _).injective (Fin.ext (P.assembly.root_index.trans v.2.symm))
    exact r.trans (congrArg some u)
  have u : (g.plate i).fixed = none := P.assembly.blueprint.fixed_other i h
  simp [u,h]

theorem strip_entry (e : (g.plate i).Edge) (l : 0 < ((g.plate i).K e).shift) (b z : Bool) :
    H.entry g (i:=i) (.strip e l b z) =
      H.emit i (P.index i e) (which (P:=P) i e b) (dangling i (P.index i e)) z := by
  have w : (Key.strip e l b z).swinging = dangling i (P.index i e) := by
    simp only [Key.swinging,dangling,ne_eq,fixed g]
  rw [entry,w]
  rfl

theorem four {A B : Type} (f : A → Bool → B) (a c : A) (r : Bool) (x : B) :
    x ∈ [f a false,f c false,f c true,f a true] ↔
      ∃ b z : Bool, f (if b = r then a else c) z = x := by
  cases r <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Bool.exists_bool,
    Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] <;> grind

theorem listed_strip (e : (g.plate i).Edge) (l : 0 < ((g.plate i).K e).shift) (x : ExplicitFile.Entry) :
    x ∈ H.border i (P.index i e) ↔
      ∃ b z, H.entry g (i:=i) (.strip e l b z) = x := by
  have a := four (fun v => H.emit i (P.index i e) v (dangling i (P.index i e)))
    (P.index i e) (step (P.index i e)) (P.rim i).rev x
  refine a.trans ?_
  refine exists_congr fun b => exists_congr fun z => ?_
  exact iff_of_eq (congrArg (fun u => u = x) (H.strip_entry g e l b z).symm)

#print axioms listed_strip
end Pattern.Coating
end PairedInteger.Strip.Topology
end
