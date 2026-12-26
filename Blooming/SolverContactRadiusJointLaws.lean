import SolverContactRadiusJointRead
import SolverContactRadiusJointGap
import SolverContactRadiusTensor
import SolverRelayLaws

namespace Bridge.Workspace.Relay
open Complexity LeanCanny.ETR Triangular
noncomputable section

theorem jointLaws : JointLaws := by
  intro X s n k M N P h c le hn hk hp hh hM hN hc
  obtain ⟨E,B,R,hE,hB,hR,f,hf,ok⟩ := Tensor.Input.pinned hn hk hp hh le
  obtain ⟨m,hm,width⟩ := hN.indexWidth
  have cap (x : X) : N x ≤ 2^(m x) := (width x).le
  refine ⟨fun x => Tensor.Combined.menu (M x) (cap x) (c x) (f x),
    Tensor.Combined.menu_read (c:=c) (f:=f) hn hk hM hN hm cap hE hB hR hc hf,?_⟩
  intro x z g live I _ clear
  obtain ⟨C,nz,law⟩ := ok x
  intro a ha
  exact Tensor.Combined.gap (cap:=cap x) (f:=f x) (c:=c x) (le:=le x) (P:=P x) (h:=h x)
    (z:=z) nz (law z) live (clear a ha)

#print axioms jointLaws
end
end Bridge.Workspace.Relay
