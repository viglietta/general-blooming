import StripSourceWriter
import StripSourceOrder

namespace SaddleMount.Strip.Source.Order
open ExplicitNormal EffectivePlane FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.DividerSpine (Chain Cuts)
open scoped Classical

variable {C : Chain} {M k : ℕ} {A : Cuts C (count M)} {right : Bool} {s : ℚ} {r : ℝ}

def Rendered (r : ℝ) (right : Bool) (A : Cuts C (count M)) (s : ℚ) (k : ℕ) : Prop :=
  let a := Station.base s k
  let p := pins s right k M
  let n := line s right k M
  let bs := panels s right k M
  Ready r right A k ∧ Design r right A k (rootBits k) a n p ∧
    bs.length = count M ∧ (strips s right k M).length = count M + 1 ∧
    bends 4 bs a ∧ Traces r right A k bs a id ∧ Seams r right A k bs a n ∧
    ∀ ps qs, bs = ps ++ qs →
      (strips s right k M)[ps.length]? = some (path ps a (fresh (parameter k) a n))

theorem traces_spec {bs ps qs : List Plane} (e : bs = ps ++ qs) (a n : Plane) (k : ℕ) :
    (traces a n k bs)[ps.length]? = some (path ps a (fresh (parameter k) a n)) := by
  have h : ps.length < bs.length+1 := by rw [e,List.length_append]; omega
  rw [traces,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h),List.getElem_ofFn]
  simp [e]

theorem render (root : ApproxRoot r k (rootBits k) (Station.base s k))
    (g : Ready r right A k)
    (d : Design r right A k (rootBits k) (Station.base s k) (line s right k M) (pins s right k M)) :
    Rendered r right A s k := by
  let u : Fin (count M) → ℚ := fun _ => crease k
  have good : ∀ i, 1 ≤ (u i)^2 := fun _ => crease_square k
  have e : panels s right k M =
      supports (Station.base s k) (pins s right k M) u (count M) :=
    front_eq root.1 (fun j => (d.2.1 j).1) (fun j => (d.2.1 j).2.1) good
  have q := d.2.2 u good
  rw [←e] at q
  refine ⟨g,d,q.1,?_,q.2.1,q.2.2.1,q.2.2.2,fun _ _ v => traces_spec v _ _ _⟩
  rw [strips,traces,List.length_ofFn,q.1]

variable {n : ℕ} {I : SingleCut.Instance n}

theorem rendered (Z : Scheme I) (j : ℕ) :
    let S := explicit_scale I
    let k := shellBits (wire I) j
    let s := radial (wire I)
    let r := sourceRadius (wire I)
    let P := reorder Z
    ApproxRoot r k (rootBits k) (Station.base s k) ∧
      Rendered (M:=Twelve.size I) r false (P.rowCuts S) s k ∧
      Rendered (M:=Twelve.size I) r true (P.colCuts S) s k := by
  intro S k s r P
  obtain ⟨root,l,u⟩ := Station.actual (reorder Z) j
  obtain ⟨v,w⟩ := both_rims (reorder Z) j
  have eq : (reorder Z).rowMark = (fun i => divider false (Twelve.size I) i.val) :=
    funext (row_mark Z)
  have et : (reorder Z).colMark = (fun i => divider true (Twelve.size I) i.val) :=
    funext (col_mark Z)
  rw [eq,last_row I] at l
  rw [et,last_col I] at u
  exact ⟨root,render root v l,render root w u⟩

def Covers (I : SingleCut.Instance n) (j : ℕ) :=
  let S := explicit_scale I
  let k := shellBits (wire I) j
  let s := radial (wire I)
  let r := sourceRadius (wire I)
  ∃ P : Scheme I,
    (∀ strict : Bool, (device P).possible strict ↔ I.canReverse) ∧
    (∀ b : Blade I, 3 ≤ (P.board S).sides b ∧ (P.board S).sides b ≤ 12) ∧
    ApproxRoot r k (rootBits k) (Station.base s k) ∧
    Rendered (M:=Twelve.size I) r false (P.rowCuts S) s k ∧
    Rendered (M:=Twelve.size I) r true (P.colCuts S) s k

theorem covers (I : SingleCut.Instance n) (j : ℕ) : Covers I j := by
  obtain ⟨Z⟩ := scheme I
  obtain ⟨v,w⟩ := device_spec (reorder Z)
  exact ⟨reorder Z,v,w,rendered Z j⟩

#print axioms covers
end SaddleMount.Strip.Source.Order

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount.Strip.Source

theorem source_supports :
    ∃ u : Word → Word, PolyTime u ∧ ∀ {m : ℕ} (I : SingleCut.Instance m) (j : ℕ),
      u (pairWords (Bridge.NCLWord.encode I) (Bridge.Emit.ones j)) =
        supportCode (wire I) (FreeNet.Distributed.Twelve.size I) j ∧ Order.Covers I j := by
  obtain ⟨u,h,e⟩ := supports_program
  exact ⟨u,h,fun I j => ⟨e I j,Order.covers I j⟩⟩

#print axioms source_supports
end PairedInteger
