import SolverFanBridgePair
import SolverFanBallMarkData
import SolverSmallAutomatic
import SolverBookReaderWriter

noncomputable section
namespace TriangleTree.SmallTest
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

def fourMarks {n : ℕ} (I : SingleCut.Instance n) : Deform.Marks (Casing.Site I) :=
  Casing.fixed I SerialTag.tag SerialTag.inj

structure Obstruction {n : ℕ} {I : SingleCut.Instance n} {μ : ℝ}
    (C : Casing I μ) (cap : ℝ) : Prop where
  anchor : (fourMarks I).Anchored C.position
  inverse : ∀ t ε, 0 < t → Deform.Gap (Casing.complex I) C.position t →
    0 < ε → ε ≤ cap →
    ∀ {f : Skin I → Face} (b : Reader.Rows (chart I)
      ((fourMarks I).position C.position t ε ∘ Casing.sew I) f),
      ∀ rule, Motion (Output.data f (Book.Development.Address.terminal b.linkage f)) rule →
        I.canReverse

variable {X : Type} {s : X → Word} {n : X → ℕ}
    {I : ∀ x, SingleCut.Instance (n x)}
    {μ : X → ℝ} (C : ∀ x, Casing (I x) (μ x))
    {M c d cap : X → ℝ}

def Writable (s : X → Word) {n : X → ℕ} (I : ∀ x, SingleCut.Instance (n x)) :=
  ∃ f g : ∀ x, Skin (I x) → Face, Nonempty (Output.Plan s (fun x => Skin (I x)) f g) ∧
    ∀ x, SoundPair (I x) (f x) (g x)

theorem writable (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x))
    (a : OnSites s (fun x => (C x).position)) (b : ∀ x, (C x).Closed)
    (z : Scalar s cap) (zp : ∀ x, 0 < cap x) (o : ∀ x, Obstruction (C x) (cap x))
    (u : Scalar s M) (v : Scalar s c) (m : Scalar s d)
    (cp : ∀ x, 0 < c x) (dp : ∀ x, 0 < d x)
    (path : ∀ x, Nonempty (Route (C x) (M x) (c x) (d x))) :
    Writable s I := by
  obtain ⟨t,ε,_,_,read,sel⟩ := automatic C h ord a b (R:=fun x => fourMarks (I x))
    (fixed_data h ord) (fun x => (o x).anchor) z zp u v m cp dp
  let q := fun x => (fourMarks (I x)).position (C x).position (t x) (ε x)
  let f := fun x => Casing.initial (I x) (q x)
  have p : ∀ x, Reader.Rows (chart (I x)) (q x ∘ Casing.sew (I x)) (f x) :=
    fun x => (sel x).rows
  let g := fun x => Book.Development.Address.terminal (p x).linkage (f x)
  refine ⟨f,g,⟨full_plan h ord p read⟩,fun x => ?_⟩
  obtain ⟨w⟩ := path x
  have r := sel x
  exact r.pair (p x) (b x) w ((o x).inverse (t x) (ε x) r.pos r.gap r.small r.limit (p x))

#print axioms writable
end TriangleTree.SmallTest
