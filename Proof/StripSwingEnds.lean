import StripSwingLand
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

open SaddleMount.EffectivePlane (det meet rhs cross)

theorem swap_last (a b c : Plane) : meet a b c = meet a c b := by
  have e : det a c b = -det a b c := by simp [det,dot,cross];ring
  have f : rhs a c b = -rhs a b c := by ext <;> simp [rhs,cross] <;> ring
  simp only [meet,e,f,inv_neg,neg_smul,smul_neg,neg_neg]

def which (i : Tile J) (e : (P.assembly.surface i).Edge) (b : Bool) :=
  if b = (P.rim i).rev then P.index i e else step (P.index i e)

theorem which_first (i : Tile J) :
    Function.Bijective (fun e : (P.assembly.surface i).Edge => which (P:=P) i e false) := by
  have h : (fun e : (P.assembly.surface i).Edge => which (P:=P) i e false) =
      (P.rim i).tag (P.frame i) := by
    funext e
    rw [←(P.rim i).starting (P.frame i) e]
    unfold which
    change (if false = (P.rim i).rev then P.index i e else step (P.index i e)) =
      first (P.rim i).rev (P.index i e)
    cases (P.rim i).rev <;> rfl
  rw [h]
  exact Equiv.bijective _

theorem alignedCorner (i : Tile J) (e : (P.assembly.surface i).Edge) (b : Bool) (z : ℚ) :
    H.sample i (P.index i e) (P.index i ((P.assembly.surface i).angle e b)) z =
      H.pointAt i (which i e b) z := by
  by_cases t : b = (P.rim i).rev
  · rw [which,ite_eq_left t,t,(index_at i _).1]
    rfl
  rw [which,ite_eq_right t]
  rcases (P.assembly.cyclic i).touch e b with r|r
  · change P.index i ((P.assembly.surface i).angle e b) = step (P.index i e) at r
    rw [r,pointAt,back_step]
    exact swap_last _ _ _
  exact False.elim (t ((P.assembly.surface i).angle_inj e ((P.index i).injective
    (r.trans (index_at i e).1.symm))))

#print axioms alignedCorner
end Pattern.Coating
end PairedInteger.Strip.Topology
end
