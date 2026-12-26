import SolverTriangularSerialWingAddress
import SolverTriangularSerialWingEdge

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem exists_read {Y : Ω → Type} [∀ x, Layout (Y x)]
    [∀ x, Fintype (Y x)] [∀ x, SerialTag (Y x)]
    (l : Listed s Y) (P : ∀ x, Y x → Prop)
    (a : Flag (Computes.extend s (labels Y)) (fun y => P y.1 y.2)) :
    Flag s (fun x => ∃ i, P x i) :=
  (Flag.absent l (F:=P) a).neg.iff (fun _ => by simp)

theorem vacant_read (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {i : ∀ x, A (I x)} {j : ∀ x, B (I x)}
    (a : Computes s (fun x => code (i x))) (b : Computes s (fun x => code (j x))) :
    Flag s (fun x => vacant (I x) (i x) (j x)) :=
  Serial.cells h ord (l:=i) (k:=j) a b
    (fun q => [@decide (q = none) (Classical.propDecidable _)])

theorem test (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Policy (I x))
    {i j : Ω → ℕ} (u : Count s i) (v : Count s j) :
    Flag s (fun x => ∃ a b : Small (links (I x)),
      a.val = i x ∧ b.val = j x ∧ conflict (I x) a b) := by
  let Y := fun x => Edge (links (I x)) × Small (links (I x))
  let t := labels Y
  let P := fun x (z : Y x) => (src (enough (I x)) z.1).val = i x ∧ z.2.val = j x ∧
    ¬vacant (I x) (init (I x) z.2) (target (I x) (dst z.1))
  have d := links_read h
  have l : Listed s Y := (edgeList d).prod (Listed.fin (d.add (Count.const s 1)))
  suffices k : Flag (Computes.extend s t) (fun y => P y.1 y.2) by
    apply (exists_read l P k).iff
    intro x
    constructor
    · rintro ⟨⟨e,b⟩,a,r,c⟩
      exact ⟨_,b,a,r,e,rfl,c⟩
    · rintro ⟨a,b,z,r,e,rfl,c⟩
      exact ⟨⟨e,b⟩,z,r,c⟩
  let p := fun y : Sigma Y => y.1
  let e := fun y : Sigma Y => y.2.1
  let b := fun y : Sigma Y => y.2.2
  have z : Computes (Computes.extend s t) (fun y => pairWords (code (e y)) (ones (b y).val)) :=
    Computes.inner s t
  have bv : Count (Computes.extend s t) (fun y => (b y).val) := z.snd
  have w := src_read (n:=fun y => links (I (p y))) (fun y => enough (I (p y))) (e:=e) z.fst
  have r := dst_read (n:=fun y => links (I (p y))) (e:=e) z.fst
  have f := init_read (h.weaken t) (i:=b) bv
  have g := target_read (h.weaken t) (j:=fun y => dst (e y)) r
  have a := vacant_read (h.weaken t) (fun y => ord (p y))
    (i:=fun y => init (I (p y)) (b y)) (j:=fun y => target (I (p y)) (dst (e y))) f g
  exact (Flag.eq w (u.weaken t)).both ((Flag.eq bv (v.weaken t)).both a.neg)

#print axioms test

end TriangleTree.Comparisons.Wing
