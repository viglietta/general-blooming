import IntegerTriangleHardShape
import IntegerTriangleFileWriter
import SolverFanBridgeUniform

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Triangles
open TriangleTree TriangleTree.SmallTest
open FiniteDrawing SaddleShell Complexity Bridge
open FreeNet.Distributed.Twelve.ShellScale.Code
open TriangleTree.Book.Jacket.Repaired
open TriangleTree.Growth.Cover (Skin)
open SaddleMount.ExplicitNormal (V)
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

def Upstream : Prop :=
  ∃ (q : ∀ i : NCLWord.Input, Points i.2) (n : ∀ i : NCLWord.Input, Skin i.2 → V),
    Transfer.Access request (k:=fun i => i.1) (fun i => i.2) q n ∧
    (∀ i, Realized i.2 (q i)) ∧
    (∀ i, ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved i.2 (q i) Y W) ∧
    ∀ i j, (indexed i.2 (q i) j (n i j)).Valid (q i)

theorem wrong_syntax {w : Word} (h : (check w).headD false ≠ true)
    (r : ContactPolicy) (b : Bool) : ¬ language r b w :=
  fun a => h ((syntax_iff w r b).mp a).1

theorem read_code (f : File) (r : ContactPolicy) (b : Bool) :
    language r b (code f) ↔ ∃ M : Motion (solid f) r, b = true → M.Strict := by
  constructor
  · rintro ⟨g,h,m⟩
    have a : embed g = embed f := Binary.injective h
    unfold solid
    rw [← a]
    exact m
  exact fun m => ⟨f,rfl,m⟩

structure OutputFor (i : NCLWord.Input) (w : Word) (f : File) : Prop where
  written : w = code f
  syntax_ok : (check w).headD false = true
  decoded : FreeNet.Physical.Drawing.decodeFile w = some (embed f)
  count : f.length = 4 * Fintype.card (Book.Output.Tag i.2) + 4
  shape : Shape f
  correct : ∀ r b, (i.2.canReverse ↔ language r b w) ∧
    (i.2.canReverse ↔ ∃ M : Motion (solid f) r, b = true → M.Strict)

theorem output_of_certified {i : NCLWord.Input} {w : Word} {f : File} (e : w = code f)
    (h : Transfer.Certified i.2 f) : OutputFor i w f := by
  subst w
  obtain ⟨c,d,a,g,h,_⟩ := h
  exact ⟨rfl,(check_spec _).mpr ⟨f,rfl⟩,d,c,shape_of_endpoints a g,
    fun r b => ⟨(h r b).symm,(h r b).symm.trans (read_code f r b)⟩⟩

theorem from_ncl (t : Upstream) :
    ∃ u : Word → Word, PolyTime u ∧
      ∀ i : NCLWord.Input, ∃ f : File, OutputFor i (u (NCLWord.encode i.2)) f := by
  obtain ⟨q,n,h,r,m,a⟩ := t
  obtain ⟨u,p,b⟩ := Transfer.writer (I:=fun i : NCLWord.Input => i.2)
    (Computes.source request) h r m a
  refine ⟨u,p,fun i => ?_⟩
  obtain ⟨f,e,v⟩ := b i
  exact ⟨f,output_of_certified e v⟩

theorem valid_outputs (t : Upstream) (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (i : NCLWord.Input) (f : File),
      u w = code f ∧ (check (u w)).headD false = true ∧
      FreeNet.Physical.Drawing.decodeFile (u w) = some (embed f) ∧
      f.length = 4 * Fintype.card (Book.Output.Tag i.2) + 4 ∧
      Shape f ∧ (A w ↔ i.2.canReverse) ∧
      ∀ r b, (A w ↔ language r b (u w)) ∧
        (A w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict) := by
  obtain ⟨u,p,a⟩ := from_ncl t
  obtain ⟨i,q,j⟩ := TwoRows.signed_hard A h
  refine ⟨fun w => u (request (i w)),polyTime_comp (g:=u) p q,fun w => ?_⟩
  obtain ⟨f,d⟩ := a (i w)
  exact ⟨i w,f,d.written,d.syntax_ok,d.decoded,d.count,d.shape,j w,
    fun r b => ⟨(j w).trans (d.correct r b).1,(j w).trans (d.correct r b).2⟩⟩

theorem pspace_complete (t : Upstream) (r : ContactPolicy) (b : Bool) :
    TapeSpace.InPSPACE (language r b) ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A (language r b) := by
  refine ⟨membership r b,fun A h => ?_⟩
  obtain ⟨u,p,k⟩ := valid_outputs t A h
  refine ⟨u,p,fun w => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,a⟩ := k w
  exact (a r b).1

#print axioms from_ncl
#print axioms valid_outputs
#print axioms pspace_complete
end ContinuousBlooming.Drawings.Integer.Triangles
end
