import SolverContactRadiusGraph

namespace FiniteDrawing.FiniteZero.ContactRadius.Form
open Complexity Bridge.Workspace LeanCanny.ETR LeanCanny.Connectivity Set Thom
open Bridge.Emit (ones)
open Axes (Atlas Labels sample)
open SingleCut (Reach)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {n k d e : X → ℕ} {f a b : X → Formula}
  {A : ∀ x, Fin (vars (n x) (f x) (k x)) → Poly}
  {B : ∀ x, Fin (extraVars (n x) (f x) (k x)) → Poly}

theorem search (solve : CompactPath) (r : Ready s n f k)
    (hn : Space s (fun x => ones (n x))) (hf : Space s (fun x => (f x).toData.toBits))
    (ha : Space s (fun x => (a x).toData.toBits)) (hb : Space s (fun x => (b x).toData.toBits))
    (v : AA s n k d f A) (w : BB s n k e f B) :
    let E x := rel (n x) (f x) (k x) (d x) (e x) (A x) (B x)
    let U x := sample (mainTerm (n x) (f x) (k x)) (d x) (A x)
    Space s (fun x => [decide (∃ i j,
      check (n x) (f x) (a x) (k x) (U x i) ∧
      check (n x) (f x) (b x) (k x) (U x j) ∧ Reach (E x) i j)]) := by
  intro E U
  let W x i j :=
    check (n x) (f x) (a x) (k x) (U x i) ∧
    check (n x) (f x) (b x) (k x) (U x j) ∧ Reach (E x) i j
  apply v.exists_label (fun x i => ∃ j, W x i j)
  intro Y t x i ctx hi
  apply (v.lift x ctx).exists_label (fun y j => W (x y) (i y) j)
  intro Z m y j link hj
  let z := x ∘ y
  have master : Space m (fun o => s (z o)) := ctx.lift y link
  have V := v.lift z master
  have g := r.lift z master
  have l := hn.lift z master
  have h := hf.lift z master
  have src := check_space (u:=fun o => U (z o) (i (y o))) (k:=k ∘ z) l h (ha.lift z master)
    (fun a b c h => V.sample_read (i:=fun o => i (y o)) (hi.lift y link) a b c h)
  have tgt := check_space (u:=fun o => U (z o) (j o)) (k:=k ∘ z) l h (hb.lift z master)
    (fun a b c h => V.sample_read (i:=j) hj a b c h)
  have path := V.reach_space (E:=fun o => E (z o)) (i:=fun o => i (y o)) (j:=j)
    (fun a b c e l₁ l₂ => graph_read solve g l h V (w.lift z master) a b c e l₁ l₂)
    (hi.lift y link) hj
  apply (src.andDecide (tgt.andDecide path)).change
  intro o
  simp only [List.cons.injEq,and_true]
  apply Axes.bit_equal
  rfl

theorem decide_path (solve : CompactPath) {u v : ∀ x, Fin (n x) → ℝ}
    (hn : Space s (fun x => ones (n x))) (hf : Space s (fun x => (f x).toData.toBits))
    (ha : Space s (fun x => (a x).toData.toBits)) (hb : Space s (fun x => (b x).toData.toBits))
    (arity : ∀ x, (f x).arity ≤ n x)
    (src : ∀ x, Denotes (n x) (a x) (u x)) (tgt : ∀ x, Denotes (n x) (b x) (v x)) :
    Space s (fun x => [decide (JoinedIn (Signs.accepted (n x) (f x)) (u x) (v x))]) := by
  have mark := marked_space hf ha hb
  obtain ⟨L,h⟩ := ready hn mark
  obtain ⟨D,C,r⟩ := Axes.atlas h.mainDim h.main
  obtain ⟨F,G,t⟩ := Axes.atlas h.linkDim h.link
  apply (search solve h hn mark ha hb r t).change
  intro x
  simp only [List.cons.injEq,and_true]
  apply Axes.bit_equal
  exact (reduction (arity x) (src x) (tgt x) (h.ok x) (r.samples x) (t.samples x)).symm

#print axioms decide_path
end
end FiniteDrawing.FiniteZero.ContactRadius.Form
