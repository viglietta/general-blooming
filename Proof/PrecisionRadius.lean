import PrecisionData

noncomputable section
namespace PairedInteger.Radical
open TriangleTree TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 260000

open Book.Development (radius limit)
open Book.Jacket (Casing)
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {μ : X → ℝ}


theorem point_radius {A : X → Type} [∀ x, Serial.Layout (A x)]
    [∀ x, SerialTag (A x)] [∀ x, Fintype (A x)]
    (l : Serial.Listed s A) (p : ∀ x, A x → Point) (a : Numeric.TriangleTree.SmallTest.OnSites s p) :
    ∃ R : X → ℝ, Tame s R ∧ ∀ x, 0 < R x ∧
      ∀ i, Blade.Joint.Error.Close (p x i) (R x) := by
  let φ := fun x i => radius (p x i)
  have h := Numeric.TriangleTree.SmallTest.radius_read (X:=Sigma A) (s:=Computes.extend s (Serial.labels A))
    (p:=fun y => p y.1 y.2) a
  obtain ⟨n,t,e⟩ := h.self.1.bound
  obtain ⟨k,w,v⟩ := envelope l t
  refine ⟨fun x => 2^k x,(Tame.rational w.binaryPower).change (fun x => by push_cast; rfl),
    fun x => ⟨by positivity,fun i => ?_⟩⟩
  exact (limit (p x i)).widen (((le_abs_self _).trans (e ⟨x,i⟩)).trans
    (pow_le_pow_right₀ (by norm_num) (v x i)))

#print axioms point_radius
end PairedInteger.Radical
end
