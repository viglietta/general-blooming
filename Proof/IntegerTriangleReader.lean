import SolverBookAddressSew
import IntegerTriangleSeams

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Serial (Layout labels code Listed)
open Output (family plus Tag Fans RowFan ColFan)
open Growth Comparisons Comparisons.Wing FanSample Bridge
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {X : Type} {s : X → Word}
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
open Blade.Joint (Corner)
open Jacket
open Repaired (switchSide exchange)

theorem orientation_codes :
    Read (A:=fun x => Cover.Outer (I x)) s
      (fun x i => [switchSide (I x) i]) := by
  refine either (s:=s) (A:=fun x => Fans (I x) ⊕ (A (I x) ⊕ B (I x)))
    (B:=fun x => Cover.BorderL (I x) ⊕ Cover.BorderR (I x)) _ ?_ ?_
  · exact either (s:=s) (A:=fun x => Fans (I x)) (B:=fun x => A (I x) ⊕ B (I x))
      (fun x i => [switchSide (I x) (.inl i)]) (Computes.const _ [false]) (Computes.const _ [true])
  refine either (s:=s) (A:=fun x => Cover.BorderL (I x))
    (B:=fun x => Cover.BorderR (I x)) _ ?_ ?_
  · refine either (s:=s) (A:=fun x => Fin (Fintype.card (A (I x))))
      (B:=fun _ => Unit ⊕ Bool) _ (Computes.const _ [false]) ?_
    refine either (s:=s) (A:=fun _ => Unit) (B:=fun _ => Bool) _ (Computes.const _ [true]) ?_
    have b := Computes.inner s (labels (fun _ : X => Bool))
    apply (b.choose (Computes.const _ [false]) (Computes.const _ [true])).change
    rintro ⟨x,(_|_)⟩ <;> rfl
  exact either (s:=s) (A:=fun x => Fin (Fintype.card (B (I x)))) (B:=fun _ => Bool)
    (fun x i => [switchSide (I x) (.inr (.inr i))]) (Computes.const _ [false])
    (Computes.inner s (labels (fun _ : X => Bool)))

theorem adjusted_bit (b : Bool) :
    Read (A:=fun x => Cover.Outer (I x)) s
      (fun x i => [exchange (switchSide (I x) i) b]) := by
  apply ((orientation_codes (s:=s) (I:=I)).choose
    (Computes.const _ [!b]) (Computes.const _ [b])).change
  rintro ⟨x,i⟩
  change (if switchSide (I x) i then [!b] else [b]) = [exchange (switchSide (I x) i) b]
  cases switchSide (I x) i <;> rfl

include h ord

theorem adjusted_edge (b : Bool) :
    Read (A:=fun x => Cover.Outer (I x)) s
      (fun x i => code (Repaired.u (I x) i b)) := by
  apply ((adjusted_bit (s:=s) (I:=I) b).choose
    (edge_names h ord true) (edge_names h ord false)).change
  rintro ⟨x,i⟩
  change (if exchange (switchSide (I x) i) b then code (Casing.edgeIDs (I x) i true)
    else code (Casing.edgeIDs (I x) i false)) =
    code (Casing.edgeIDs (I x) i (exchange (switchSide (I x) i) b))
  cases exchange (switchSide (I x) i) b <;> rfl

theorem strip_index (c : Corner) :
    Read (A:=fun x => Σ _ : Cover.Outer (I x), Fin 2) s
      (fun x i => code (Repaired.labels (I x) (.inr i) c)) := by
  let D := fun x => Σ _ : Cover.Outer (I x), Fin 2
  let a := labels D
  let k := fun y : Sigma D => (⟨y.1,y.2.1⟩ : Sigma (fun x => Cover.Outer (I x)))
  have m : Computes (family s D) (fun y => pairWords (code y.2.1) (code y.2.2)) :=
    Computes.inner s a
  have l := (Computes.outer s a).pair m.fst
  have r := (direction h ord).lift k l
  let f := fun y : Sigma D => Rim.mount (Cover.select (I y.1)) (Repaired.u (I y.1)) y.2.1
  let g := fun y : Sigma D => Rim.extra (α:=Casing.Identifier (I y.1)) y.2.1 ∘
    exchange (switchSide (I y.1) y.2.1)
  have e : ∀ b, Computes (family s D) (fun y => code (f y b)) :=
    fun b => (Computes.const _ [false]).cat (r.pair ((adjusted_edge h ord b).lift k l))
  have p : ∀ b, Computes (family s D) (fun y => code (g y b)) :=
    fun b => (Computes.const _ [true]).cat
      (m.fst.pair ((adjusted_bit (s:=s) (I:=I) b).lift k l))
  apply (pair_read (E:=fun y : Sigma D => Casing.Cut (I y.1)) (k:=fun y => y.2.2)
    (b:=fun y => (Cover.select (I y.1) y.2.1).1) (u:=f) (v:=g) r m.snd e p c).change
  rintro ⟨x,i,j⟩
  simp only [f,g,Repaired.labels,Repaired.cut,Function.comp_apply,Casing.rowPair]
  cases c <;> split_ifs <;> rfl

theorem repaired_cut (c : Corner) :
    Read (A:=fun x => Cover.Skin (I x)) s
      (fun x i => code (Repaired.labels (I x) i c)) := by
  refine either (s:=s) (A:=fun x => (Tag (I x) ⊕ Fin 2) ⊕ Tag (I x))
    (B:=fun x => Σ _ : Cover.Outer (I x), Fin 2) _ ?_ (strip_index h ord c)
  simp only [Repaired.covers]
  refine either (s:=s) (A:=fun x => Tag (I x) ⊕ Fin 2)
    (B:=fun x => Tag (I x)) _ ?_ (cover_codes h true c)
  exact either (s:=s) (A:=fun x => Tag (I x)) (B:=fun _ => Fin 2)
    (fun x i => code (Casing.cutIDs (I x) (.inl (.inl i)) c))
    (cover_codes h false c) (link_codes h c)

theorem repaired_site (c : Corner) :
    Read (A:=fun x => Cover.Skin (I x)) s
      (fun x i => code (Repaired.sewn (I x) i c)) := by
  let k := fun y : Sigma (fun x => Cover.Skin (I x)) =>
    (⟨y.1,Repaired.labels (I y.1) y.2 c⟩ : Sigma (fun x => Casing.Cut (I x)))
  exact (sew_codes h ord).lift k ((Computes.outer s (names I)).pair (repaired_cut h ord c))

#print axioms repaired_cut
#print axioms repaired_site
end TriangleTree.Book.Development.Address
end
