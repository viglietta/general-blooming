import SolverBookAddressUnswap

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

theorem pivot {D E : X → Type} [∀ x, Layout (E x)] [∀ x, FreeNet.SerialTag (E x)]
    (all : Listed s E) (e : ∀ x, D x ≃ E x) (T : ∀ x, Rooted (D x))
    (j : ∀ x, D x) (a : ∀ x, (T x).step (j x) (T x).root)
    (c : Computes s (fun x => code (e x (j x))))
    (p : Parents s (labels E) (fun x => (T x).rename (e x))) :
    Parents s (labels E)
      (fun x => ((T x).pivot (j x) (a x)).rename (e x)) := by
  constructor
  · apply (p.root.choose (c.weaken (labels E)) p.above).change
    rintro ⟨x,i⟩
    by_cases d : i = e x (T x).root
    · subst i
      simp [Rooted.rename,Rooted.pivot,labels]
    have b : (e x).symm i ≠ (T x).root := fun w => d ((e x).symm_apply_eq.mp w)
    simp [Rooted.rename,Rooted.pivot,b,d,labels]
  have y := all.tag id (Computes.source s) (i:=fun x => e x (j x)) c
  apply (Count.eq all.tags (y.weaken (labels E))).change
  intro k
  exact @switch _ _ _ (Classical.propDecidable _)
    ⟨fun b => FreeNet.SerialTag.inj b,fun w => congrArg FreeNet.SerialTag.tag w⟩

theorem cap_code {k : ℕ} (J : SingleCut.Instance k) (b : Bool) :
    code (Cover.labels J (.inr (.inl (extra .right _ b)))) = [true,true,true,b] := by
  change code (Output.rightTag J (encode (extra .right _ b))) = _
  rw [show encode (extra .right (Fintype.card (B J)) b) = .inr (.inr b) from
    Clear.Order.Layout.encode_decode .right (.inr (.inr b))]
  rfl

include h ord in
theorem rear :
    Parents s (labels (fun x => Tag (I x))) (fun x => Cover.rear (I x)) := by
  have t := Output.all h ord (Output.borders h)
  let e := fun x => Cover.labels (I x)
  let j := fun x => (Cover.front (I x)).start
  let b := fun x => (j x).move (.inl (Cover.front_link (I x)))
  let c := fun x => (b x).move (.inl (Cover.first_edge (I x)))
  have q₁ : Computes s (fun x => code (e x (.inr (Cover.right (I x)).root))) :=
    (Computes.const s [false,true,false,true]).change (fun x =>
      (congrArg Serial.code (Cover.right_name (I x))).symm)
  have q₂ : Computes s (fun x => code (e x (Cover.connector (I x)))) :=
    (Computes.const s [true,true,true,false]).change (fun x => (cap_code (I x) false).symm)
  have q₃ : Computes s (fun x => code (e x (Cover.bridge (I x)))) :=
    (Computes.const s [true,true,true,true]).change (fun x => (cap_code (I x) true).symm)
  have p₁ := pivot t e (fun x => (j x).tree) (fun x => .inr (Cover.right (I x)).root)
    (fun x => (j x).towards (.inl (Cover.front_link (I x)))) q₁ (drawing h)
  have p₂ := pivot t e (fun x => (b x).tree) (fun x => Cover.connector (I x))
    (fun x => (b x).towards (.inl (Cover.first_edge (I x)))) q₂ p₁
  exact pivot t e (fun x => (c x).tree) (fun x => Cover.bridge (I x))
    (fun x => (c x).towards (.inl (Cover.next_edge (I x)))) q₃ p₂

theorem back_root :
    Computes s (fun x => code (Cover.rear (I x)).root) := by
  apply (Computes.const s [true,true,true,true]).change
  intro x
  rw [Cover.rear_name]
  exact (cap_code _ true).symm

include h ord in
theorem core :
    Parents s (labels (fun x => Rim.Core (Tag (I x))))
      (fun x => Rim.spine (Cover.drawing (I x)) (Cover.rear (I x))) := by
  let Z := fun _ : X => Fin 2
  let Y := fun x => Tag (I x)
  have p := join (A:=Y) (B:=Z) (s:=s)
    (p:=fun x => (Cover.rear (I x)).root)
    (drawing h) (line s (fun _ => 1)) (back_root (I:=I))
  exact join (A:=plus Y Z) (B:=Y) (s:=s)
    (p:=fun _ => .inr 1) p (rear h ord) (Computes.const _ [true,true])

#print axioms pivot
#print axioms rear
#print axioms core
end TriangleTree.Book.Development.Address
