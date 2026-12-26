import SolverContactRadiusReach

namespace FiniteDrawing.FiniteZero.ContactRadius
open Complexity Bridge.Workspace LeanCanny.ETR Set Thom
open SectionTerms (locus)
open Bridge.Emit (ones)
open scoped Classical
noncomputable section

def CompactPath : Prop :=
  ∀ {X : Type} {s : X → Word} {n : X → ℕ} {P : X → Term}
    {a b : ∀ x, Fin (n x) → ℝ},
    Space s (fun x => ones (n x)) →
    Space s (fun x => (P x).toData.toBits) →
    (∀ x, IsCompact (locus (n x) (P x))) →
    VectorRead s a → VectorRead s b →
    (∀ x, a x ∈ locus (n x) (P x)) → (∀ x, b x ∈ locus (n x) (P x)) →
    Space s (fun x => [decide (JoinedIn (locus (n x) (P x)) (a x) (b x))])

namespace Form
open Axes (Atlas Labels sample)
variable {X : Type} {s : X → Word} {n k d e : X → ℕ} {f : X → Formula}
  {A : ∀ x, Fin (vars (n x) (f x) (k x)) → Poly}
  {B : ∀ x, Fin (extraVars (n x) (f x) (k x)) → Poly}

theorem Ready.lift (h : Ready s n f k) {Y : Type} {t : Y → Word}
    (x : Y → X) (ctx : Space t (fun y => s (x y))) :
    Ready t (n ∘ x) (f ∘ x) (k ∘ x) :=
  ⟨h.count.lift x ctx,h.mainDim.lift x ctx,h.linkDim.lift x ctx,
    h.main.lift x ctx,h.link.lift x ctx,fun y => h.ok (x y)⟩

abbrev AA (s : X → Word) (n k d : X → ℕ) (f : X → Formula)
    (A : ∀ x, Fin (vars (n x) (f x) (k x)) → Poly) :=
  Atlas s (fun x => vars (n x) (f x) (k x)) d (fun x => mainTerm (n x) (f x) (k x)) A
abbrev BB (s : X → Word) (n k e : X → ℕ) (f : X → Formula)
    (B : ∀ x, Fin (extraVars (n x) (f x) (k x)) → Poly) :=
  Atlas s (fun x => extraVars (n x) (f x) (k x)) e (fun x => linkTerm (n x) (f x) (k x)) B

theorem directed_space (solve : CompactPath) (r : Ready s n f k)
    (a : AA s n k d f A) (b : BB s n k e f B)
    {i j : ∀ x, Labels (mainTerm (n x) (f x) (k x)) (d x) (A x)}
    (hi : Short s (fun x => (i x).val.val)) (hj : Short s (fun x => (j x).val.val)) :
    Space s (fun x => [decide (Shell.directed (dim (n x) (f x)) (n x) (k x)
      (poly (n x) (f x)) (sample (mainTerm (n x) (f x) (k x)) (d x) (A x))
      (sample (linkTerm (n x) (f x) (k x)) (e x) (B x)) (i x) (j x))]) := by
  let U x := sample (mainTerm (n x) (f x) (k x)) (d x) (A x)
  let V x := sample (linkTerm (n x) (f x) (k x)) (e x) (B x)
  let S x := source (n x) (f x) (k x)
  let m x := vars (n x) (f x) (k x)
  let W x q :=
    JoinedIn (S x) (U x (i x)) (Layout.fst (m x) (n x) (V x q)) ∧
    JoinedIn (S x) (U x (j x)) (Layout.snd (m x) (n x) (V x q))
  have run : Space s (fun x => [decide (∃ q, W x q)]) := by
    apply b.exists_label W
    intro Y t x q ctx hq
    have rv : VectorRead (n:=fun y => extraVars (n (x y)) (f (x y)) (k (x y))) t
        (fun y => V (x y) (q y)) :=
      fun z l c h => (b.lift x ctx).sample_read (i:=q) hq z l c h
    have valid (y : Y) : V (x y) (q y) ∈ links (n (x y)) (f (x y)) (k (x y)) := by
      rw [← links_eq]
      exact (b.samples (x y)).valid (q y)
    have left := solve (n:=m ∘ x) (a:=fun y => U (x y) (i (x y)))
      (b:=fun y => Layout.fst (m (x y)) (n (x y)) (V (x y) (q y)))
      (r.mainDim.lift x ctx) (r.main.lift x ctx)
      (fun _ => main_compact _ _ _)
      (fun z l c h => (a.lift x ctx).sample_read (i:=fun y => i (x y)) (hi.lift x ctx) z l c h)
      (fun z l c h => first_read (n:=n ∘ x) (f:=f ∘ x) (k:=k ∘ x) (p:=fun y => V (x y) (q y)) rv z l c h)
      (fun y => (a.samples (x y)).valid (i (x y))) (fun y => (Shell.Pair.lower (valid y)).1)
    have right := solve (n:=m ∘ x) (a:=fun y => U (x y) (j (x y)))
      (b:=fun y => Layout.snd (m (x y)) (n (x y)) (V (x y) (q y)))
      (r.mainDim.lift x ctx) (r.main.lift x ctx)
      (fun _ => main_compact _ _ _)
      (fun z l c h => (a.lift x ctx).sample_read (i:=fun y => j (x y)) (hj.lift x ctx) z l c h)
      (fun z l c h => second_read (r.lift x ctx) (p:=fun y => V (x y) (q y)) rv z l c h)
      (fun y => (a.samples (x y)).valid (j (x y))) (fun y => (Shell.Pair.lower (valid y)).2.1)
    apply (left.andDecide right).change
    intro y
    simp only [List.cons.injEq,and_true]
    apply Axes.bit_equal
    rfl
  apply run.change
  intro x
  simp only [List.cons.injEq,and_true]
  apply Axes.bit_equal
  rfl

theorem either_space {a b : X → Prop} [DecidablePred a] [DecidablePred b]
    (ha : Space s (fun x => [decide (a x)])) (hb : Space s (fun x => [decide (b x)])) :
    Space s (fun x => [decide (a x ∨ b x)]) := by
  apply (ha.notDecide.andDecide hb.notDecide).notDecide.change
  intro x
  by_cases u : a x <;> by_cases v : b x <;> simp [u,v]

def rel (n : ℕ) (f : Formula) (k d e : ℕ)
    (A : Fin (vars n f k) → Poly) (B : Fin (extraVars n f k) → Poly) :=
  graph n f k (sample (mainTerm n f k) d A) (sample (linkTerm n f k) e B)

theorem graph_read (solve : CompactPath) (r : Ready s n f k)
    (hn : Space s (fun x => ones (n x))) (hf : Space s (fun x => (f x).toData.toBits))
    (a : AA s n k d f A) (b : BB s n k e f B) :
    Atlas.EdgeRead s (fun x => rel (n x) (f x) (k x) (d x) (e x) (A x) (B x)) := by
  intro Y t x i j ctx hi hj
  have u := r.lift x ctx
  have v := a.lift x ctx
  have w := b.lift x ctx
  have left := live_space (u:=fun y => sample (mainTerm (n (x y)) (f (x y)) (k (x y)))
      (d (x y)) (A (x y)) (i y)) (k:=k ∘ x) (hn.lift x ctx) (hf.lift x ctx)
    (fun z l c h => v.sample_read (i:=i) hi z l c h)
  have right := live_space (u:=fun y => sample (mainTerm (n (x y)) (f (x y)) (k (x y)))
      (d (x y)) (A (x y)) (j y)) (k:=k ∘ x) (hn.lift x ctx) (hf.lift x ctx)
    (fun z l c h => v.sample_read (i:=j) hj z l c h)
  have dir := either_space (directed_space (i:=j) (j:=i) solve u v w hj hi)
    (directed_space (i:=i) (j:=j) solve u v w hi hj)
  apply (left.andDecide (right.andDecide dir)).change
  intro y
  simp only [List.cons.injEq,and_true]
  apply Axes.bit_equal
  rfl

#print axioms graph_read
end Form
end
end FiniteDrawing.FiniteZero.ContactRadius
