import SolverSampleShellAfter
import SolverFanBridgeReduction

noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell (Point ContactPolicy)
open Book Book.Jacket Book.Development Book.Development.Address
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
open Blade.Joint (starts)
open FanSample.Deck (vertices)
open Output (data triangular)
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option maxHeartbeats 240000

namespace Drawing
variable {D : Type}

theorem start_vertices {f g : D → Face} (i : D) :
    starts (data f g) i = vertices (f i) := by
  ext z
  simp [starts,data,Output.row,vertices]

structure Endpoints (F : FiniteDrawing.Data D) : Prop extends Genuine F where
  proper : ∀ i, ∃ a b : Face, starts F i = vertices a ∧ stops F i = vertices b ∧
    0 < Spine.size a ∧ 0 < Spine.size b
  contacts : ∀ i j, i ≠ j → Contact F i j

theorem inspect {n : ℕ} {I : SingleCut.Instance n} {f g : Skin I → Face}
    {F : FiniteDrawing.Data D} (k : Genuine F)
    (u : SoundPair I f g) (e : Same F (data f g)) : Endpoints F := by
  refine ⟨k,?_,fun _ _ h => k.contact h⟩
  intro i
  exact ⟨f (e.labels i),g (e.labels i),(sameStart e i).trans (start_vertices _),
    (sameStop e i).trans (stop_eq _),u.proper (e.labels i)⟩

end Drawing

def CheckedFile (w : Word) :=
  ∃ p, Physical.Drawing.decodeFile w = some p ∧ triangular p ∧
    Drawing.Endpoints (Paired.contents (decodeRows p))

theorem CheckedFile.valid {w : Word} (h : CheckedFile w) : ValidFile w := by
  obtain ⟨p,e,t,v⟩ := h
  exact ⟨p,e,t,v.toGenuine⟩

theorem Presentation.audit {n : ℕ} {I : SingleCut.Instance n} {w : Word}
    (h : Presentation I w) : CheckedFile w := by
  obtain ⟨p,e,t,v⟩ := h.valid
  obtain ⟨q,a,_,f,g,u,⟨b⟩⟩ := h
  have z : p = q := Option.some.inj (e.symm.trans a)
  subst q
  exact ⟨p,e,t,Drawing.inspect v u b⟩

theorem Uniform.audited (q : Uniform) (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ w, CheckedFile (u w) ∧
      ∀ d : ContactPolicy, ∀ y : Bool, A w ↔ Occurrence.Affine.onWord d y (u w) := by
  let s := fun i : NCLWord.Input => NCLWord.encode i.2
  obtain ⟨u,t,k⟩ := Writable.machine q
  obtain ⟨i,p,ok⟩ := TwoRows.signed_hard A h
  exact ⟨fun w => u (s (i w)),polyTime_comp (g:=u) t p,fun w =>
    ⟨(k (i w)).1.audit,fun d y => (ok w).trans ((k (i w)).2 d y).symm⟩⟩

theorem Uniform.coordinates (q : Uniform) (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ w, ∃ p,
      Physical.Drawing.decodeFile (u w) = some p ∧ triangular p ∧
      Drawing.Endpoints (Paired.contents (decodeRows p)) ∧
      ∀ d : ContactPolicy, ∀ b : Bool, A w ↔
        ∃ M : Motion (Paired.contents (decodeRows p)) d, b = true → M.Strict := by
  obtain ⟨u,t,k⟩ := q.audited A h
  refine ⟨u,t,fun w => ?_⟩
  obtain ⟨⟨p,e,a,g⟩,v⟩ := k w
  exact ⟨p,e,a,g,fun d b => (v d b).trans (Paired.decoder e d b)⟩

#print axioms Uniform.coordinates
#print axioms Presentation.audit
#print axioms Uniform.audited
end TriangleTree.SmallTest
