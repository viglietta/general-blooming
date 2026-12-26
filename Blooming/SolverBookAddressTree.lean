import SolverBookAddressOutput
import SolverTreeSkin
import SolverBookOutputInventory
import SolverShellShiftTileCode

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (tail_poly)
open Serial (Layout labels code Listed)
open Output (family plus)
open Growth (Rooted)
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {X : Type} {s : X → Word}

variable {A B : X → Type} [∀ x, Layout (A x)] [∀ x, Layout (B x)]

abbrev Read (s : X → Word) {A : X → Type} [∀ x, Layout (A x)] (f : ∀ x, A x → Word) :=
  Computes (family s A) (fun y => f y.1 y.2)

theorem either (f : ∀ x, A x ⊕ B x → Word)
    (u : Read (A:=A) s (fun x i => f x (.inl i)))
    (v : Read (A:=B) s (fun x i => f x (.inr i))) :
    Read (A:=plus A B) s f := by
  obtain ⟨l,p,e⟩ := u
  obtain ⟨r,q,d⟩ := v
  have h := Computes.inner s (labels (plus A B))
  have t := (Computes.outer s (labels (plus A B))).pair (h.map (tail_poly polyTime_id))
  apply (h.choose (t.map q) (t.map p)).change
  rintro ⟨x,i|j⟩
  · exact e ⟨x,i⟩
  exact d ⟨x,j⟩

variable {T : ∀ x, Rooted (A x)} {S : ∀ x, Rooted (B x)}

theorem join (u : Parents s (labels A) T) (v : Parents s (labels B) S)
    {p : ∀ x, A x} (w : Computes s (fun x => code (p x))) :
    Parents s (labels (plus A B)) (fun x => (T x).join (S x) (p x)) := by
  constructor
  · refine either (s:=s) (A:=A) (B:=B)
      (fun x i => code (((T x).join (S x) (p x)).parent i))
      ((Computes.const _ [false]).cat u.above) ?_
    have d := (Computes.const _ [false]).cat (w.weaken (labels B))
    apply (v.root.choose d ((Computes.const _ [true]).cat v.above)).change
    rintro ⟨x,j⟩
    by_cases e : j = (S x).root
    · simp [Rooted.join,e]
      rfl
    simp [Rooted.join,labels,e]
    rfl
  refine Computes.change (either (s:=s) (A:=A) (B:=B)
    (fun x i => [decide (i=((T x).join (S x) (p x)).root)]) ?_ ?_) (fun y => by simp)
  · exact u.root.change (fun _ => by simp [Rooted.join])
  exact (Computes.const _ [false]).change (fun _ => by simp [Rooted.join])

theorem switch {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    [decide p] = [decide q] := by
  by_cases a : p
  · rw [decide_eq_true a,decide_eq_true (h.mp a)]
  rw [decide_eq_false a,decide_eq_false (mt h.mpr a)]

theorem line (s : X → Word) (n : X → ℕ) :
    Parents s (labels (fun x => Fin (n x+1))) (fun x => Rooted.line (n x)) := by
  let e := labels (fun x => Fin (n x+1))
  have k : Count (Computes.extend s e) (fun y => y.2.val) := Computes.inner s e
  refine ⟨k.sub (Count.const _ 1),?_⟩
  apply (Count.eq k (Count.const _ 0)).change
  intro y
  exact @switch _ _ _ (Classical.propDecidable _) ⟨fun a => Fin.ext a,fun a => congrArg Fin.val a⟩

variable {D : ∀ x, B x → Type} [∀ x j, Layout (D x j)]

abbrev branches (D : ∀ x, B x → Type) (x : X) := Sigma (D x)

theorem mount (u : Parents s (labels A) T)
    {F : ∀ x i, Rooted (D x i)}
    (v : Parents (family s B) (labels (fun y => D y.1 y.2)) (fun y => F y.1 y.2))
    {p : ∀ x, B x → A x} (w : Read (A:=B) s (fun x i => code (p x i))) :
    Parents s (labels (plus A (branches D))) (fun x => (T x).mount (F x) (p x)) := by
  let t := family s (branches D)
  let k := fun y : Sigma (branches D) => (⟨y.1,y.2.1⟩ : Sigma B)
  let j := fun y : Sigma (branches D) =>
    (⟨k y,y.2.2⟩ : Sigma (fun y : Sigma B => D y.1 y.2))
  have h : Computes t (fun y => pairWords (code y.2.1) (code y.2.2)) :=
    Computes.inner s (labels (branches D))
  have h₁ := (Computes.outer s (labels (branches D))).pair h.fst
  have h₂ := h₁.pair h.snd
  have r := v.root.lift j h₂
  have a := (Computes.const _ [false]).cat (w.lift k h₁)
  have b := (Computes.const _ [true]).cat (h.fst.pair (v.above.lift j h₂))
  constructor
  · refine either (s:=s) (A:=A) (B:=branches D)
      (fun x i => code (((T x).mount (F x) (p x)).parent i))
      ((Computes.const _ [false]).cat u.above) ?_
    apply (r.choose a b).change
    rintro ⟨x,i,l⟩
    by_cases e : l = (F x i).root
    · simp [Rooted.mount,Rooted.mountParent,k,j,e]
      rfl
    simp [Rooted.mount,Rooted.mountParent,labels,k,j,e]
    rfl
  refine Computes.change (either (s:=s) (A:=A) (B:=branches D)
    (fun x i => [decide (i=((T x).mount (F x) (p x)).root)]) ?_ ?_) (fun y => by simp)
  · exact u.root.change (fun _ => by simp [Rooted.mount])
  exact (Computes.const _ [false]).change (fun _ => by simp [Rooted.mount])

#print axioms line
#print axioms join
#print axioms mount
end TriangleTree.Book.Development.Address
