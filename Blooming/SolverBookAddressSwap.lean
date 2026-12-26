import SolverBookAddressBoard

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

variable {D E : X → Type} [∀ x, Layout (D x)] [∀ x, Layout (E x)]
    {T : ∀ x, Rooted (D x)}

theorem rename (a : Parents s (labels D) T) (e : ∀ x, D x ≃ E x)
    (u : Read (A:=D) s (fun x i => code (e x i)))
    (v : Read (A:=E) s (fun x i => code ((e x).symm i))) :
    Parents s (labels E) (fun x => (T x).rename (e x)) := by
  let k := fun y : Sigma E => (⟨y.1,(e y.1).symm y.2⟩ : Sigma D)
  let j := fun y : Sigma E => (⟨y.1,(T y.1).parent (k y).2⟩ : Sigma D)
  have b := (Computes.outer s (labels E)).pair v
  have r := a.above.lift k b
  refine ⟨u.lift j ((Computes.outer s (labels E)).pair r),?_⟩
  apply (a.root.lift k b).change
  intro y
  exact switch ((e y.1).symm_apply_eq)

theorem addTag (b : Word) :
    Read (A:=D) s (fun _ i => b ++ code i) :=
  (Computes.const _ b).cat (Computes.inner s (labels D))

theorem indexed {m : X → ℕ} (a b : Word) (f : ∀ x, Option (Cut (m x)) → Word)
    (k : ∀ x i, f x (some i) = a ++ ones i.val) (l : ∀ x, f x none = b) :
    Read (A:=fun x => Option (Cut (m x))) s f := by
  refine via (B:=fun x => Cut (m x) ⊕ Fin 1) (fun _ => Serial.opt) (fun _ _ => rfl) _ ?_
  refine either (s:=s) (A:=fun x => Cut (m x)) (B:=fun _ => Fin 1) _ ?_ ?_
  · exact (addTag (s:=s) (D:=fun x => Cut (m x)) a).change (fun y => (k y.1 y.2).symm)
  exact (Computes.const _ b).change (fun y => (l y.1).symm)

private theorem tagL :
    Read (A:=fun x => Cover.LTile (I x)) s
      (fun x i => code (Cover.labels (I x) (.inl (.inl i)))) := by
  let m := fun x => Fintype.card (A (I x))
  refine via (B:=fun x => Tags (m x)) (fun x => Clear.Order.Layout.equiv .left (m x))
    (fun _ _ => rfl) _ ?_
  have h₀ (x : X) (t : Tags (m x)) :
      Cover.labels (I x) (.inl (.inl (decode .left t))) = Output.leftTag (I x) t := by
    change Output.leftTag _ (encode (decode .left t)) = _
    rw [Clear.Order.Layout.encode_decode]
  change Read (A:=fun x => Tags (m x)) s
    (fun x t => code (Cover.labels (I x) (.inl (.inl (decode .left t)))))
  simp only [h₀]
  refine either (A:=fun x => Option (Cut (m x))) (B:=fun x => Fin (m x) ⊕ Bool)
    (s:=s) _ ?_ (addTag [true,false])
  exact indexed (m:=m) [false,true,true,false] [false,true,false,false] _ (fun _ _ => rfl)
    (fun _ => rfl)

private theorem tagR :
    Read (A:=fun x => Cover.RTile (I x)) s
      (fun x i => code (Cover.labels (I x) (.inr (.inl i)))) := by
  let m := fun x => Fintype.card (B (I x))
  refine via (B:=fun x => Tags (m x)) (fun x => Clear.Order.Layout.equiv .right (m x))
    (fun _ _ => rfl) _ ?_
  have h₀ (x : X) (t : Tags (m x)) :
      Cover.labels (I x) (.inr (.inl (decode .right t))) = Output.rightTag (I x) t := by
    change Output.rightTag _ (encode (decode .right t)) = _
    rw [Clear.Order.Layout.encode_decode]
  change Read (A:=fun x => Tags (m x)) s
    (fun x t => code (Cover.labels (I x) (.inr (.inl (decode .right t)))))
  simp only [h₀]
  refine either (A:=fun x => Option (Cut (m x))) (B:=fun x => Fin (m x) ⊕ Bool)
    (s:=s) _ ?_ (addTag [true,true])
  exact indexed (m:=m) [false,true,true,true] [false,true,false,true] _ (fun _ _ => rfl)
    (fun _ => rfl)

theorem to_tag :
    Read (A:=fun x => Cover.Board (I x)) s (fun x i => code (Cover.labels (I x) i)) := by
  refine either (s:=s) (A:=fun x => Cover.Left (I x)) (B:=fun x => Cover.Right (I x)) _ ?_ ?_
  · refine either (s:=s) (A:=fun x => Cover.LTile (I x)) (B:=fun x => RowFan (I x))
      _ (tagL (I:=I)) ?_
    exact addTag (D:=fun x => RowFan (I x)) [false,false,false]
  refine either (s:=s) (A:=fun x => Cover.RTile (I x)) (B:=fun x => ColFan (I x))
    _ (tagR (I:=I)) ?_
  exact addTag (D:=fun x => ColFan (I x)) [false,false,true]

#print axioms rename
#print axioms to_tag
end TriangleTree.Book.Development.Address
