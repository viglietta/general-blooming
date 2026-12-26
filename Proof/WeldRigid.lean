import WeldCost
import WeldLoop
import CompilePairLegal

noncomputable section
namespace Welded
open SaddleShell FiniteDrawing FiniteDrawing.Occurrence FiniteDrawing.Compile
open FiniteDrawing.Compile.Serial
open Complexity
open Bridge.Emit (ones)
open ContinuousBlooming.Drawings.Integer
open scoped Classical

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def lockRows (x : Binary.File) (i j : Face x) : QF (Wire x) :=
  allFin (x.get i).length fun a => allFin (x.get j).length fun b =>
    eq ((distance (moving x i a) (moving x j b)).sub
      (distance (pinned x false i a) (pinned x false j b)))

def lockPair (f : File) (i j : Rows f) : QF (Wire (embed f)) :=
  if seam f i j then lockRows (embed f) i j else trueF

def rigidFormula (f : File) : QF (Wire (embed f)) :=
  allFin (embed f).length fun i => allFin (embed f).length fun j => lockPair f i j

private theorem lockRows_ok (x : Binary.File) (i j : Face x) (y : State x) :
    holds (Poly.ev (lift x y)) (lockRows x i j) ↔
      ∀ a b, sqDist (y i a) (y j b) = sqDist (start x i a) (start x j b) := by
  simp only [lockRows,allFin_ok,Compile.eq_ok,Poly.sub_ev,sub_eq_zero,distance_ok]
  change (∀ a b, sqDist (y i a) (y j b) =
    sqDist (view (lift x y) x (pinned x false) i a) (view (lift x y) x (pinned x false) j b)) ↔ _
  rw [pinned_view]
  rfl

theorem rigid_ok (f : File) (y : Positions f) :
    holds (Poly.ev (lift (embed f) y)) (rigidFormula f) ↔ locked f y := by
  simp only [rigidFormula,allFin_ok,locked]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases h : seam f i j <;> simp [lockPair,h,trueF,lockRows_ok]

section
variable {X : Type} {s : X → Word} {V : X → Type} {d : X → ℕ}
    (num : ∀ x, V x ≃ Fin (d x))

private theorem serialDistance {p q : ∀ x, Corn (V x)}
    (h : ∀ k : Axis, Computes s (fun x => term (num x) (axisAt (p x) k)))
    (g : ∀ k : Axis, Computes s (fun x => term (num x) (axisAt (q x) k))) :
    Computes s (fun x => term (num x) (distance (p x) (q x))) := by
  obtain ⟨a,pa,ha⟩ := h .x
  obtain ⟨b,pb,hb⟩ := h .y
  obtain ⟨c,pc,hc⟩ := h .z
  obtain ⟨u,pu,hu⟩ := g .x
  obtain ⟨v,pv,hv⟩ := g .y
  obtain ⟨w,pw,hw⟩ := g .z
  have m : Fast3 (fun z => (a z,b z,c z)) := ⟨pa,pb,pc⟩
  have n : Fast3 (fun z => (u z,v z,w z)) := ⟨pu,pv,pw⟩
  refine ⟨_,dist_poly m n,fun x => ?_⟩
  rw [ha,hb,hc,hu,hv,hw]
  exact dist_ok (num x) (p x) (q x)

private theorem serialSame {p q : ∀ x, Poly (V x)}
    (h : Computes s (fun x => term (num x) (p x)))
    (g : Computes s (fun x => term (num x) (q x))) :
    Computes s (fun x => form (num x) (eq ((p x).sub (q x)))) := by
  exact ((h.combine g sub sub_poly).map (one_poly 1 polyTime_id)).change
    (fun x => Serial.eq_ok (num x) (p x) (q x))

private theorem pairDistance {m n : X → ℕ} {u : ∀ x, Fin (m x) → Corn (V x)}
    {v : ∀ x, Fin (n x) → Corn (V x)} (a : ReadsCorners s num u) (b : ReadsCorners s num v) :
    Computes (Computes.extend (Computes.extend s (Computes.num (n:=m)))
      (Computes.num (n:=fun y => n y.1)))
      (fun z => term (num z.1.1) (distance (u z.1.1 z.1.2) (v z.1.1 z.2))) := by
  let f := Computes.num (n:=m)
  let r := Computes.num (n:=fun y : Σ x, Fin (m x) => n y.1)
  have h := ((Computes.outer s f).weaken r).pair (Computes.inner (Computes.extend s f) r)
  apply serialDistance (s:=Computes.extend (Computes.extend s f) r) (fun z => num z.1.1) (p:=fun z => u z.1.1 z.1.2) (q:=fun z => v z.1.1 z.2)
  · exact fun k => (a k).weaken r
  · exact fun k => (b k).lift (fun z : Σ y : Σ x, Fin (m x), Fin (n y.1) => ⟨z.1.1,z.2⟩) h
end

section
variable {X : Type} {s : X → Word} {x : X → Binary.File} {i j : ∀ z, Face (x z)}

private theorem readRow (h : Computes s (fun z => Binary.code (x z)))
    (l : Computes s (fun z => ones (i z).val)) (t : Option Bool) :
    ReadsCorners s (fun z => number (x z))
      (fun z => positions t (⟨x z,i z,i z⟩ : Duo) (i z)) := by
  intro k
  have u := indexed_term (x:=x) (d:=i) h l t k
  cases t <;> simpa only [positions,Compile.pinned,pinOut,moving,axisAt_triple,link] using u

private theorem rowCost (h : Computes s (fun z => Binary.code (x z)))
    (l : Computes s (fun z => ones (i z).val))
    (r : Computes s (fun z => ones (j z).val)) :
    Computes s (fun z => form (number (x z)) (lockRows (x z) (i z) (j z))) := by
  have a := indexed_size (x:=x) (d:=i) h l
  have b := indexed_size (x:=x) (d:=j) h r
  have dist (t : Option Bool) := pairDistance (fun z => number (x z))
    (readRow (x:=x) (i:=i) h l t) (readRow (x:=x) (i:=j) h r t)
  unfold lockRows
  refine form_allFin (fun z => number (x z)) _ a ?_
  let f := Computes.num (n:=fun z => ((x z).get (i z)).length)
  let g := Computes.num (n:=fun z : Σ z, Slot (x z) (i z) => ((x z.1).get (j z.1)).length)
  refine form_allFin (s:=Computes.extend s f) (fun z => number (x z.1)) _ (b.weaken f) ?_
  exact serialSame (s:=Computes.extend (Computes.extend s f) g) (fun z => number (x z.1.1)) (dist none) (dist (some false))
end

private theorem pairCost (h : SeamCost) {X : Type} {s : X → Word} {f : X → File}
    {i j : ∀ x, Rows (f x)} (c : Computes s (fun x => code (f x)))
    (l : Computes s (fun x => ones (i x).val))
    (r : Computes s (fun x => ones (j x).val)) :
    Computes s (fun x => form (number (embed (f x))) (lockPair (f x) (i x) (j x))) := by
  have a := rowCost (x:=fun x => embed (f x)) (i:=i) (j:=j) c l r
  have b := h (f:=f) (i:=i) (j:=j) c l r
  apply (b.run.choose a (Computes.const s yes)).change
  intro x
  by_cases e : seam (f x) (i x) (j x) <;> simp [lockPair,e,List.headD]
  rfl

theorem rigid_cost (h : SeamCost) :
    Computes code (fun f => form (number (embed f)) (rigidFormula f)) := by
  have c := Computes.source code
  have a : Computes code (fun f => ones (embed f).length) :=
    (c.map Indexed.faces_poly).change (fun f => (Indexed.counts (embed f)).1)
  let l := Computes.num (n:=fun f => (embed f).length)
  let r := Computes.num (n:=fun z : Σ f, Rows f => (embed z.1).length)
  unfold rigidFormula
  refine form_allFin (fun f => number (embed f)) _ a ?_
  refine form_allFin (fun z => number (embed z.1)) _ (a.weaken l) ?_
  exact pairCost h (s:=Computes.extend (Computes.extend code l) r) (f:=fun z => z.1.1) (i:=fun z => z.1.2) (j:=fun z => z.2)
    ((c.weaken l).weaken r) ((Computes.inner code l).weaken r) (Computes.inner _ r)

end Welded
end
