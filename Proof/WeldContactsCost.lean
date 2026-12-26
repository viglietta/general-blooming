import WeldContacts
import WeldLoop

noncomputable section
namespace Welded
open SaddleShell FiniteDrawing FiniteDrawing.Occurrence FiniteDrawing.Compile
open FiniteDrawing.Compile.Serial
open ContinuousBlooming.Drawings.Integer
open Complexity
open Bridge.Emit (ones)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

namespace Clearance
section
variable {X : Type} {s : X → Word} {x : X → Binary.File} {i j : ∀ z, Face (x z)}

private theorem readRow (h : Computes s (fun z => Binary.code (x z)))
    (l : Computes s (fun z => ones (i z).val)) (t : Option Bool) :
    ReadsCorners s (fun z => number (x z))
      (fun z => positions t (⟨x z,i z,i z⟩ : Duo) (i z)) := by
  intro k
  have u := indexed_term (x:=x) (d:=i) h l t k
  cases t <;> simpa only [positions,Compile.pinned,pinOut,moving,axisAt_triple,link] using u

end
variable {X : Type} {s : X → Word} {f : X → File} {i j : ∀ x, Rows (f x)}
variable {p q : ∀ x, At (f x)}

theorem countRows (a : Computes s (fun x => code (f x))) :
    Computes s (fun x => ones (embed (f x)).length) :=
  (a.map Indexed.faces_poly).change fun x => (Indexed.counts (embed (f x))).1

theorem graphCost (a : Computes s (fun x => code (f x)))
    (b : Computes s (fun x => ones (i x).val))
    (hp : ReadsMark s (fun x => node (f x)) p)
    (hq : ReadsMark s (fun x => node (f x)) q) :
    Computes s (fun x => stream (affine (node (f x)))
      (graphTest (pinned (embed (f x)) false (i x)) (moving (embed (f x)) (i x)) (p x) (q x))) :=
  graph_machine _ (indexed_size (x:=fun x => embed (f x)) (d:=i) a b)
    (readRow (x:=fun x => embed (f x)) (i:=i) a b (some false))
    (readRow (x:=fun x => embed (f x)) (i:=i) a b none) hp hq

theorem innerCost (sc : SeamCost) (a : Computes s (fun x => code (f x)))
    (b : Computes s (fun x => ones (i x).val))
    (hp : ReadsMark s (fun x => node (f x)) p) :
    Computes s (fun x => stream (affine (node (f x))) (innerTest (f x) (i x) (p x))) := by
  let c := Computes.num (n:=fun x => (embed (f x)).length)
  let t := Computes.extend s c
  let g := fun z : Σ x, Rows (f x) => f z.1
  have h : Computes t (fun z => code (g z)) := a.weaken c
  have m : Computes t (fun z => ones z.2.val) := Computes.inner s c
  have sz := indexed_size (s:=t) (x:=fun z => embed (g z)) (d:=fun z => z.2) h m
  have u := inside_machine (fun z => node (g z)) sz
    (readRow (s:=t) (x:=fun z => embed (g z)) (i:=fun z => z.2) h m (some false)) (hp.weaken c)
  have tr := (Computes.sBot t (fun z => affine (n:=18) (node (g z)))).negate
  have sh := sc (s:=t) (f:=g) (i:=fun z => i z.1) (j:=fun z => z.2) h (b.weaken c) m
  have eq := index_eq (s:=t) (n:=fun z => (embed (g z)).length)
    (i:=fun z => z.2) (j:=fun z => i z.1) m (b.weaken c)
  exact Computes.allFin (fun x k => if k = i x then trueF else if seam (f x) (i x) k then trueF
    else .neg (insideTest (pinned (embed (f x)) false k) (p x)))
    (countRows a) (eq.select tr (sh.run.select tr u.negate))

theorem pairCost (sc : SeamCost) (a : Computes s (fun x => code (f x)))
    (b : Computes s (fun x => ones (i x).val))
    (c : Computes s (fun x => ones (j x).val)) :
    Computes s (fun x => form (node (f x)) (clearPair (f x) (i x) (j x))) := by
  let e := fun x => node (f x)
  have hp := slots_mark (s:=s) (n:=18) e 0 1 2
  have hq := slots_mark (s:=s) (n:=18) e 3 4 5
  have hu := slots_mark (s:=s) (n:=18) e 6 7 8
  exact forall_machine e ((graphCost (i:=i) a b hp hu).implies
    ((graphCost (i:=j) a c hq hu).implies ((innerCost (i:=i) sc a b hp).implies
      ((innerCost (i:=j) sc a c hq).implies (agree_machine e hp hq)))))

end Clearance
theorem clear_cost (h : SeamCost) :
    Computes code (fun f => form (number (embed f)) (clearFormula f)) := by
  have c := Computes.source code
  have a : Computes code (fun f => ones (embed f).length) :=
    (c.map Indexed.faces_poly).change (fun f => (Indexed.counts (embed f)).1)
  let l := Computes.num (n:=fun f => (embed f).length)
  let r := Computes.num (n:=fun z : Σ f, Rows f => (embed z.1).length)
  unfold clearFormula
  refine form_allFin (fun f => number (embed f)) _ a ?_
  refine form_allFin (fun z => number (embed z.1)) _ (a.weaken l) ?_
  exact Clearance.pairCost h (s:=Computes.extend (Computes.extend code l) r) (f:=fun z => z.1.1) (i:=fun z => z.1.2) (j:=fun z => z.2)
    ((c.weaken l).weaken r) ((Computes.inner code l).weaken r) (Computes.inner _ r)

end Welded
end
