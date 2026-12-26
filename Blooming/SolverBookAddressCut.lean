import SolverBookAddressRim
import SolverBookAddressFace
import SolverBookAddressSkin

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Serial (Layout labels code Listed)
open Output (family plus)
open Growth (Rooted)
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {X : Type} {s : X → Word}

open Comparisons Comparisons.Wing FanSample
open Growth
open Output (Tag Fans RowFan ColFan RowPages ColPages Body Boundary Supports Pages)
open SaddleKin (Side)
open Clear.Order.Layout (Tile Tags spine encode decode extra)
open Balance.Zigzag (Cut)
open Bridge
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
open Blade.Joint (Corner)
open Jacket
open Clear.Order.Layout (indices Span rep upper)

open Casing (rowPair cutIDs)

variable {E : X → Type} [∀ x, Layout (E x)] {u v : ∀ x, Bool → E x}
    {b : X → Bool} {k : X → Fin 2}

private theorem choice {a w : X → Word} (d : Computes s (fun x => [b x]))
    (f : Computes s a) (g : Computes s w) :
    Computes s (fun x => if b x then a x else w x) :=
  (d.choose f g).change fun _ => rfl

theorem pair_read (d : Computes s (fun x => [b x])) (j : Count s (fun x => (k x).val))
    (a : ∀ l, Computes s (fun x => code (u x l)))
    (w : ∀ l, Computes s (fun x => code (v x l))) (c : Corner) :
    Computes s (fun x => code (rowPair (u x) (v x) (b x) (k x) c)) := by
  have e : Computes s (fun x => [decide (k x = 0)]) :=
    (Count.eq j (Count.const _ 0)).change (fun x =>
      switch ⟨fun z => Fin.ext z,fun z => congrArg Fin.val z⟩)
  cases c
  · apply (choice d (w true) (a false)).change
    intro x
    unfold rowPair
    split <;> split <;> rfl
  · apply (choice d (choice e (a false) (w false)) (choice e (a true) (w true))).change
    intro x
    simp only [rowPair,decide_eq_true_eq]
    split <;> split <;> rfl
  apply (choice d (choice e (a true) (a false)) (choice e (w true) (w false))).change
  intro x
  simp only [rowPair,decide_eq_true_eq]
  split <;> split <;> rfl

include h

theorem link_codes (c : Corner) :
    Read (A:=fun _ => Fin 2) s (fun x j => code (cutIDs (I x) (Rim.link j) c)) := by
  let e := labels (fun _ : X => Fin 2)
  let p := family s (fun _ => Fin 2)
  refine pair_read (E:=fun y : Sigma (fun _ : X => Fin 2) => Casing.Cut (I y.1))
    (u:=fun y => Rim.name false ∘ Casing.bridgeIDs (I y.1))
    (v:=fun y => Rim.name true ∘ Casing.bridgeIDs (I y.1)) (b:=fun _ => false)
    (k:=fun y => y.2) (Computes.const p [false]) (Computes.inner s e) ?_ ?_ c
  · exact fun l => (Computes.const _ [false]).cat
      ((Computes.const _ [false]).pair ((end_bridge h l).weaken e))
  exact fun l => (Computes.const _ [false]).cat
    ((Computes.const _ [true]).pair ((end_bridge h l).weaken e))

theorem cover_codes (rear : Bool) (c : Corner) :
    Read (A:=fun x => Tag (I x)) s
      (fun x i => code (Rim.name (κ:=Cover.Outer (I x)) rear (Casing.faceIDs (I x) i c))) :=
  (Computes.const _ [false]).cat ((Computes.const _ [rear]).pair (face_names h c))

include ord

theorem skin_names :
    Listed s (fun x => Casing.Cut (I x)) :=
  ((Listed.bool s).prod (identifiers h ord)).sum ((outer_list h ord).prod (Listed.bool s))

theorem strip_codes (c : Corner) :
    Read (A:=fun x => Σ _ : Cover.Outer (I x), Fin 2) s
      (fun x i => code (cutIDs (I x) (.inr i) c)) := by
  let D := fun x => Σ _ : Cover.Outer (I x), Fin 2
  let a := labels D
  let k := fun y : Sigma D => (⟨y.1,y.2.1⟩ : Sigma (fun x => Cover.Outer (I x)))
  have m : Computes (family s D) (fun y => pairWords (code y.2.1) (code y.2.2)) :=
    Computes.inner s a
  have l := (Computes.outer s a).pair m.fst
  have r := (direction h ord).lift k l
  refine pair_read (E:=fun y : Sigma D => Casing.Cut (I y.1)) (k:=fun y => y.2.2)
    (b:=fun y => (Cover.select (I y.1) y.2.1).1)
    (u:=fun y => Rim.mount (Cover.select (I y.1)) (Casing.edgeIDs (I y.1)) y.2.1)
    (v:=fun y => Rim.extra y.2.1) r m.snd ?_ ?_ c
  · exact fun b => (Computes.const _ [false]).cat (r.pair ((edge_names h ord b).lift k l))
  exact fun b => (Computes.const _ [true]).cat (m.fst.pair (Computes.const _ [b]))

theorem cut_names (c : Corner) :
    Read (A:=fun x => Cover.Skin (I x)) s
      (fun x i => code (cutIDs (I x) i c)) := by
  refine either (s:=s) (A:=fun x => (Tag (I x) ⊕ Fin 2) ⊕ Tag (I x))
    (B:=fun x => Σ _ : Cover.Outer (I x), Fin 2) _ ?_ (strip_codes h ord c)
  refine either (s:=s) (A:=fun x => Tag (I x) ⊕ Fin 2)
    (B:=fun x => Tag (I x)) _ ?_ (cover_codes h true c)
  exact either (s:=s) (A:=fun x => Tag (I x)) (B:=fun _ => Fin 2)
    (fun x i => code (cutIDs (I x) (.inl (.inl i)) c))
    (cover_codes h false c) (link_codes h c)

#print axioms cut_names
end TriangleTree.Book.Development.Address
