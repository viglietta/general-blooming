import StripTopologyAutomatic
import StripTopologyFinish

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open SaddleShell Real Set ShiftChain
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open SaddleMount.Strip.Source (crease crease_large included included_spec station_count stages sourceBits stations)
open SaddleMount.Strip.Positive (Setup)
open Complexity

def shellPlaces (J : SingleCut.Instance m) (j : ℕ) :=
  exponent (targetBits J j) (targetBits J j+1)

theorem shellPlaces_time {X : Type} {s : X → Word} {n : X → ℕ}
    {I : ∀ x, SingleCut.Instance (n x)} {j : X → ℕ} (a : Start s I) (p : Tally s j) :
    Tally s (fun x => shellPlaces (I x) (j x)) :=
  let h := target_time a p
  (Tally.const s 8).add (((Tally.const s 3).add h).mul
    ((h.add (Tally.const s 1)).add (Tally.const s 1)))

variable {ε M μ : ℝ} {j k : ℕ}

theorem angular_space (h : 1 ≤ k) (p : 0 < μ) (u : μ ≤ tiny k) {ψ : ℝ}
    (a : Initial ψ) (g : ψ ≤ 5*π/9 ∨ ψ = included (crease k)) :
    3*μ^9 < inset ψ 1 1 := by
  rcases g with m|rfl
  · have l := (inset_bounds (b:=1) zero_lt_one ⟨le_rfl,by norm_num⟩
      ⟨le_rfl,by norm_num⟩ ⟨a.1,m⟩).1
    have e : μ^9 ≤ ((1:ℝ)/2)^9 := pow_le_pow_left₀ p.le
      (u.trans ((tiny_anti h).trans_eq (by norm_num [tiny]))) _
    linarith only [l,e]
  rw [(included_spec (crease_large k)).2.2.2,crease]
  push_cast
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le u 9)
    (by norm_num : (0:ℝ) ≤ 3)).trans_lt ?_
  rw [tiny,div_pow,one_pow,←pow_mul,←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  have t := pow_lt_pow_right₀ (show (1:ℝ) < 2 by norm_num)
    (show 2+2*k < k*9 by omega)
  rw [pow_add] at t
  linarith only [t,show 0 < (2:ℝ)^(2*k) by positivity]

namespace Assembly
variable {A : Assembly J}

theorem paths (A : Assembly J) (i : Tile J) :
    (A.blueprint.path i).length ≤ groups J+1 := by
  rcases i with s|b
  · rw [A.routing.path_length]
    exact (DividerTree.support_bound s).trans (Nat.le_succ _)
  have h : A.blueprint.edge (.inl ((build J).D.mount b)) (.inr b) := rfl
  rw [A.blueprint.path_eq _ _ h,List.length_cons,A.routing.path_length]
  exact Nat.succ_le_succ (DividerTree.support_bound _)

theorem automatic (h : ∀ i, Located J i (A.surface i) ε) (b : A.Bent k)
    (d : ε ≤ tiny (targetBits J j)) (l : shellPlaces J j ≤ k) :
    ∃ μ, width μ = rimWidth k ∧ depth μ = (rimDepth k:ℝ) ∧
      A.blueprint.Good μ (tiny (reserveBits J)) π := by
  let f := targetBits J j
  have t : f ≥ 8 := by unfold f targetBits; omega
  have w : tiny f < 1/100 := (tiny_anti t).trans_lt (by norm_num [tiny])
  have t' : marginBits (digitsNeeded J) ≤ f := by unfold f targetBits; omega
  have t₁ : reserveBits J ≤ f := by unfold f targetBits; omega
  have t₂ : groups J ≤ f := by
    have a := (station_count J).2.2
    unfold stages at a
    unfold f targetBits travelBits capacityBits bits sourceBits stations
    omega
  obtain ⟨μ,hμ,e,r,s⟩ := SaddleMount.Strip.scale k
  rw [one_div,inv_pow,←one_div] at e
  have u : μ ≤ tiny k := e.le
  refine ⟨μ,r,s,Automatic.good_at A.blueprint (U:=2^f) (d:=f+1) (one_le_pow₀ (by norm_num))
    (tiny_anti t₁) (fun i => (h i).margin ⟨tiny_pos _,w⟩ (tiny_anti t')
      (d.trans (tiny_anti t'))) hμ ?_ ?_ (fun i => (A.paths i).trans (Nat.succ_le_succ t₂))⟩
  · rw [dyadic]
    exact u.trans (tiny_anti l)
  intro i
  have e₁ : 1 ≤ k := by unfold shellPlaces exponent at l; omega
  exact angular_space e₁ hμ u (A.joint i).initial (b i)

#print axioms automatic
end Assembly

namespace Pattern
variable {P : Pattern J} {B : Setup (build J) (explicit_scale J) ε M}

theorem solid (h : P.located ε) (a : P.assembly.Aligned B) (b : P.assembly.Bent k)
    (d : ε ≤ tiny (targetBits J j)) (l : 10*box J ≤ M)
    (u : M ≤ 2^capacityBits J j) (p : shellPlaces J j ≤ k) :
    ∃ μ, width μ = rimWidth k ∧ depth μ = (rimDepth k : ℝ) ∧
      ∃ g : P.assembly.blueprint.Good μ (tiny (reserveBits J)) π,
      let X := P.assembly.routing.shell g (a.landing (target_budget B d l u))
      Valid g.tree.solid g.tree.skin X.polygon ∧ X.layout.IsTree ∧ X.StrictDrawing ∧
      (∀ f, X.degree f ≤ 12) ∧
      Fintype.card X.layout.Face ≤ 14 * (1 + 2*groups J + Fintype.card (Blade J)) ∧
      (J.canReverse → ∀ rule, X.snapshot.data.Blooms rule) := by
  obtain ⟨μ,r,s,g⟩ := Assembly.automatic (P.locatedAt h) b d p
  exact ⟨μ,r,s,g,a.ready (target_budget B d l u) g⟩

#print axioms solid
#print axioms shellPlaces_time
end Pattern
end PairedInteger.Strip.Topology
end
