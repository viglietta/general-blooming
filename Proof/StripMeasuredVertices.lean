import StripMeasuredBudget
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

namespace Measured
open Travel

theorem material (i : Tile J) (t : ℕ) :
    (view J i).atNum t ∈ (build J).zone (explicit_scale J) i := by
  rw [← Scheme.region_eq _ _ (initial J)]
  let W := view J i
  exact W.P.mem (W.P.labels W.i (W.select t))

theorem actual {d : ℕ} (C : Cycle d) (F : Placement) (i : Fin d) :
    C.spatial F i ∈ (C.original F).front := by
  obtain ⟨e,rfl⟩ := (C.tag F).surjective i
  rw [← C.tag_read]
  exact (C.original F).on_front e ((C.original F).corner_mem e false)

theorem near {P : Pattern J} (h : P.located ε) (u : ε ≤ tiny (errorBits J j)) :
    Attempts.Near (build J) (explicit_scale J) P.assembly.surface := by
  intro b x hx
  let i : Tile J := .inr b
  have e : x ∈ (view J i).P.verts := by
    rcases b with l|k <;> exact hx
  obtain ⟨a,f,_⟩ := directed (view J i) ⟨x,e⟩
  let t : Fin (sideCount J i) := ⟨_,a⟩
  refine ⟨_,actual (P.rim i) (P.frame i) t,?_⟩
  have d : gap ((P.rim i).spatial (P.frame i) t) (reference J i t) ≤ ε := h i t
  rw [reference,label_spec,show (view J i).atNum t.val = x from f,swap] at d
  exact d.trans (u.trans ((tiny_anti (by unfold errorBits; omega : spanBits J j ≤ errorBits J j)).trans
    (radiusFloor J j 142 le_rfl)))

#print axioms near
end Measured
end PairedInteger.Strip.Topology
end
