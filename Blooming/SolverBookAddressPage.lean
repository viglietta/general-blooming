import SolverBookAddressTree

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout labels code Listed)
open Output (family plus)
open Growth (Rooted)
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {X : Type} {s : X → Word}

open SaddleKin (Side)
open Clear.Order.Layout (Tile Tags spine encode decode extra level upper)
open Growth
open Balance.Zigzag (Cut)

instance pageLayout (d : Side) (n : ℕ) : Layout (Tile d n) :=
  Layout.via (Clear.Order.Layout.equiv d n)

variable {n m : X → ℕ}

theorem minimum (a : Count s n) (b : Count s m) : Count s (fun x => min (n x) (m x)) := by
  apply (Count.branch (Count.lt a b) a b).change
  intro x
  dsimp only
  split
  next h => rw [min_eq_left h.le]
  next h => rw [min_eq_right (le_of_not_gt h)]

theorem depth_read (h : Count s n) {j : ∀ x, Fin (n x)}
    (a : Count s (fun x => (j x).val)) : Count s (fun x => Crossing.Strip.depth (j x)) :=
  minimum (Count.sub h (Count.const _ 1))
    (minimum (Count.add (Count.mul (Count.const _ 2) a) (Count.const _ 1))
      (Count.mul (Count.const _ 2) (Count.sub h a)))

theorem page_root (d : Side) (n : ℕ) : code (spine d n) = [false,true] := by
  change code (encode (spine d n)) = _
  simp only [spine,encode]
  rfl

theorem level_cost (d : Side) {j : ∀ x, Fin (n x)}
    (a : Count s (fun x => (j x).val)) : Computes s (fun x => code (level d (j x))) := by
  apply ((Count.eq a (Count.const _ 0)).choose (Computes.const s [false,true])
      ((Computes.const s [false,false]).cat (Count.sub a (Count.const _ 1)))).change
  intro x
  by_cases e : (j x).val = 0
  · simp [level,e,page_root]
  simp [level,e]
  rfl

theorem cap_cost (d : Side) (h : Count s n) (w : ∀ x, 0 < n x) :
    Read (A:=fun _ => Bool) s
      (fun x j => code (Page.parent (w x) (extra d (n x) j))) := by
  let k := labels (fun _ : X => Bool)
  have b := Computes.inner s k
  cases d
  · have y := (Computes.const _ [true,false]).cat (Count.sub (h.weaken k) (Count.const _ 1))
    apply (b.choose (Computes.const _ [false,true]) y).change
    rintro ⟨x,j⟩
    cases j
    · rfl
    change [false,true] = code (Page.parent (w x) (extra .left (n x) true))
    rw [show Page.parent (w x) (extra .left (n x) true) = spine .left (n x) by
      simp [Page.parent,extra,spine,upper],page_root]
  apply (b.choose (Computes.const _ [true,true,false]) (Computes.const _ [false,true])).change
  rintro ⟨x,j⟩
  cases j
  · change [false,true] = code (Page.parent (w x) (Page.middle (n x)))
    rw [show Page.parent (w x) (Page.middle (n x)) = spine .right (n x) from
      (Page.mid_edge (w x)).2,page_root]
  change [true,true,false] = code (Page.parent (w x) (Page.endcap (n x)))
  rw [show Page.parent (w x) (Page.endcap (n x)) = Page.middle (n x) from
    (Page.end_edge (w x)).2]
  change _ = code (encode (Page.middle (n x)))
  simp [Page.middle,extra,upper,encode]
  rfl

theorem via {A B : X → Type} [∀ x, Layout (A x)] [∀ x, Layout (B x)]
    (e : ∀ x, A x ≃ B x) (c : ∀ x i, code (e x i) = code i)
    (f : ∀ x, A x → Word) (a : Read (A:=B) s (fun x i => f x ((e x).symm i))) :
    Read (A:=A) s f := by
  let j := fun y : Sigma A => (⟨y.1,e y.1 y.2⟩ : Sigma B)
  have h : Computes (family s A) (fun y => family s B (j y)) :=
    (Computes.outer s (labels A)).pair ((Computes.inner s (labels A)).change
      (fun y => (c _ y.2).symm))
  exact (a.lift j h).change (fun y => by simp [j])

theorem hub_cost (d : Side) (w : ∀ x, 0 < n x) :
    Read (A:=fun x => Option (Cut (n x))) s
      (fun x i => code (Page.parent (w x) (decode d (.inl i)))) := by
  refine via (B:=fun x => Cut (n x) ⊕ Fin 1) (fun _ => Serial.opt) (fun _ _ => rfl) _ ?_
  refine either (s:=s) (A:=fun x => Cut (n x)) (B:=fun _ => Fin 1) _ ?_ ?_
  · exact level_cost (n:=fun y : Sigma (fun x => Cut (n x)) => n y.1) d
      (j:=fun y => Crossing.Strip.before y.2) (Computes.inner s (labels (fun x => Cut (n x))))
  apply (Computes.const _ [false,true]).change
  rintro ⟨x,i⟩
  change [false,true] = code (Page.parent (w x) (spine d (n x)))
  rw [show Page.parent (w x) (spine d (n x)) = spine d (n x) by
    simp [spine,Page.parent],page_root]

theorem support (d : Side) (h : Count s n) (w : ∀ x, 0 < n x) :
    Read (A:=fun x => Tile d (n x)) s (fun x i => code (Page.parent (w x) i)) := by
  refine via (B:=fun x => Tags (n x)) (fun x => Clear.Order.Layout.equiv d (n x))
    (fun _ _ => rfl) _ ?_
  refine either (s:=s) (A:=fun x => Option (Cut (n x))) (B:=fun x => Fin (n x) ⊕ Bool)
    _ (hub_cost d w) ?_
  refine either (s:=s) (A:=fun x => Fin (n x)) (B:=fun _ => Bool) _ ?_ (cap_cost d h w)
  let r := labels (fun x => Fin (n x))
  exact level_cost (n:=fun y : Sigma (fun x => Fin (n x)) => n y.1) d
    (j:=fun y => Crossing.Strip.station y.2)
    (depth_read (h.weaken r) (j:=fun y => y.2) (Computes.inner s r))

#print axioms support
end TriangleTree.Book.Development.Address
