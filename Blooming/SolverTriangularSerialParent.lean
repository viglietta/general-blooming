import SolverTriangularSerialPhase
import SolverShellShiftCellSource

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

open Bridge DividerTree
open ConvexUnfolding.SectionI.Reg3 (encodeList_append)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem mountCost (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {j : ∀ x, Blade (I x)}
    (b : Computes s (fun x => code (j x))) :
    Count s (fun x => DividerTree.phase ((schedule ord x).D.mount (j x))) := by
  let A := labels (fun x => Row (I x))
  let B := labels (fun x => Col (I x))
  exact readSum (A:=fun x => Row (I x)) (B:=fun x => Col (I x)) (v:=j) b
    (fun x v => ones (DividerTree.phase ((schedule ord x).D.mount v)))
    (((addressBook (h.weaken A)).left (fun y => (ord y.1).blocks) (l:=fun y => y.2)
      (Computes.inner s A)).phaseCost)
    (((addressBook (h.weaken B)).right (fun y => (ord y.1).blocks) (k:=fun y => y.2)
      (Computes.inner s B)).phaseCost)

def above {m : ℕ} {K : SingleCut.Instance m} (Z : Scheme K) : Tile K → Tile K
  | .inl none => Scheme.root K
  | .inl (some (b,i)) => .inl (DividerSpine.before b i)
  | .inr j => .inl (Z.D.mount j)

theorem above_eq {m : ℕ} {K : SingleCut.Instance m} (Z : Scheme K) (u : Support (groups K)) :
    code (above Z (.inl u)) = supportWord (DividerTree.phase u - 2) := by
  rcases u with _|⟨b,i⟩
  · rfl
  change code (Sum.inl (β:=Blade K) (DividerSpine.before b i)) = _
  rw [← supportWord_eq K]
  apply congrArg supportWord
  unfold DividerSpine.before
  split <;> cases b <;> simp [DividerTree.phase] <;> omega

theorem aboveCode (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {j : ∀ x, Tile (I x)}
    (b : Computes s (fun x => code (j x))) :
    Computes s (fun x => code (above (schedule ord x) (j x))) := by
  let A := fun x => Support (groups (I x))
  let B := fun x => Blade (I x)
  have u := phaseCost (n:=fun y : Sigma A => groups (I y.1)) (q:=fun y => y.2)
    (Computes.inner s (labels A))
  have v := mountCost (h.weaken (labels B)) (fun y => ord y.1)
    (j:=fun y => y.2) (Computes.inner s (labels B))
  exact readSum (A:=A) (B:=B) (v:=j) b (fun x i => code (above (schedule ord x) i))
    ((supportCost (Count.sub u (Count.const _ 2))).change
      fun y => (above_eq (schedule ord y.1) y.2).symm)
    ((supportCost v).change fun y => supportWord_eq (I y.1) _)

private theorem linked {m : ℕ} {K : SingleCut.Instance m} (Z : Scheme K) (j : Tile K)
    (e : j ≠ Scheme.root K) : Z.link (above Z j) j := by
  rcases j with (_|⟨b,i⟩)|j
  · exact (e rfl).elim
  · exact ⟨b,i,rfl,rfl⟩
  · rfl

theorem parentCode (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {j : ∀ x, Tile (I x)}
    (b : Computes s (fun x => code (j x))) (e : ∀ x, j x ≠ Scheme.root (I x)) :
    Computes s (fun x => code (((schedule ord x).predecessor (j x) (e x)).choose)) :=
  (aboveCode h ord (j:=j) b).change fun x => congrArg code
    ((schedule ord x).link_unique (linked _ _ (e x))
      ((schedule ord x).predecessor (j x) (e x)).choose_spec)

theorem linkFlag (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {i j : ∀ x, Tile (I x)}
    (a : Computes s (fun x => code (i x))) (b : Computes s (fun x => code (j x))) :
    Flag s (fun x => (schedule ord x).link (i x) (j x)) := by
  have t : Flag s (fun x => i x = above (schedule ord x) (j x)) :=
    (tiles h).same (i:=i) (j:=fun x => above (schedule ord x) (j x))
      a (aboveCode h ord (j:=j) b)
  apply ((rootFlag h (j:=j) b).neg.both t).iff
  intro x
  constructor
  · rintro ⟨e,d⟩
    rw [d]
    exact linked _ _ e
  · intro r
    have e := (schedule ord x).child_ne r
    exact ⟨e,(schedule ord x).link_unique r (linked _ _ e)⟩

#print axioms parentCode
#print axioms linkFlag
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
