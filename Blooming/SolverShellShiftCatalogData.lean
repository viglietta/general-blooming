import SolverShellShiftCatalog
import SolverShellShiftFlags
import SolverShellShiftShape

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity SaddlePolygon SaddlePolygon.Boundary
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 350000

variable {Ω : Type} {s : Ω → Word} {K : Ω → Set Point} {P : ∀ x, Outline (K x)}
    {i : ∀ x, (P x).Vertex} {A : Ω → Type} [∀ x, Fintype (A x)]
    [∀ x, Serial.Layout (A x)] [∀ x, SerialTag (A x)]

theorem Scalar.total (ls : Serial.Listed s A) (F : ∀ x, A x → ℝ)
    (h : Scalar (Computes.extend s (Serial.labels A)) (fun y => F y.1 y.2)) :
    Scalar s (fun x => ∑ a, F x a) := by
  apply (Scalar.list_sum (c:=Serial.labels A) (l:=fun x => Serial.list (A x))
    (f:=F) ls.words h).change
  intro x
  have e : (Serial.list (A x)).toFinset = Finset.univ := by ext; simp [Serial.total]
  simp only [← List.sum_toFinset _ (Serial.nodup (A x)),e]

structure CatalogData (s : Ω → Word) {K : Ω → Set Point} {P : ∀ x, Outline (K x)}
    {i : ∀ x, (P x).Vertex} {A : Ω → Type}
    [∀ x, Serial.Layout (A x)] [∀ x, SerialTag (A x)]
    (C : ∀ x, (P x).Catalog (i x) (A x)) : Prop where
  ls : Serial.Listed s A
  good : ∀ {Y : Type} {u : Y → Word} (f : Y → Ω), Computes u (fun y => s (f y)) →
    ∀ a : ∀ y, A (f y), Computes u (fun y => Serial.code (a y)) →
    Flag u (fun y => (C (f y)).good (a y))
  xy : ∀ {Y : Type} {u : Y → Word} (f : Y → Ω), Computes u (fun y => s (f y)) →
    ∀ a : ∀ y, A (f y), Computes u (fun y => Serial.code (a y)) →
    PointData u (fun y => (C (f y)).xy (a y))
  earlier : ∀ {Y : Type} {u : Y → Word} (f : Y → Ω), Computes u (fun y => s (f y)) →
    ∀ a b : ∀ y, A (f y), Computes u (fun y => Serial.code (a y)) →
    Computes u (fun y => Serial.code (b y)) → Flag u (fun y => (C (f y)).earlier (a y) (b y))

namespace CatalogData
variable {C : ∀ x, (P x).Catalog (i x) (A x)} (h : CatalogData s C)
include h

theorem size : Count s (fun x => (P x).n (i x)+1) := by
  have d := h.good Sigma.fst (Computes.outer s (Serial.labels A)) (fun y => y.2)
    (Computes.inner s (Serial.labels A))
  exact (Flag.sum h.ls (F:=fun x => (C x).good) d).change fun x =>
    congrArg Bridge.Emit.ones (C x).size

variable {Y : Type} {u : Y → Word} (f : Y → Ω) (g : Computes u (fun y => s (f y)))
include g

theorem indexOf (a : ∀ y, A (f y)) (ca : Computes u (fun y => Serial.code (a y))) :
    Count u (fun y => (C (f y)).indexOf (a y)) := by
  let c := Serial.labels (fun y => A (f y))
  have v := h.good (fun z : Σ y, A (f y) => f z.1) (g.weaken c) (fun z => z.2) (Computes.inner u c)
  have w := h.earlier (fun z : Σ y, A (f y) => f z.1) (g.weaken c) (fun z => z.2)
    (fun z => a z.1) (Computes.inner u c) (ca.weaken c)
  exact Flag.sum (h.ls.lift f g) (F:=fun y b => (C (f y)).good b ∧
    (C (f y)).earlier b (a y)) (v.both w)

theorem read (j : ∀ y, (P (f y)).Index (i (f y))) (cj : Count u (fun y => (j y).val)) :
    PointData u (fun y => ((P (f y)).labels (i (f y)) (j y)).val) := by
  let c := Serial.labels (fun y => A (f y))
  have v := h.good (fun z : Σ y, A (f y) => f z.1) (g.weaken c) (fun z => z.2) (Computes.inner u c)
  have w := h.xy (fun z : Σ y, A (f y) => f z.1) (g.weaken c) (fun z => z.2) (Computes.inner u c)
  have r := h.indexOf (fun z : Σ y, A (f y) => f z.1) (g.weaken c) (fun z => z.2) (Computes.inner u c)
  have b := v.both (Flag.eq r (cj.weaken c))
  let F := fun (k : Point → ℝ) y (a : A (f y)) =>
    if (C (f y)).good a ∧ (C (f y)).indexOf a = (j y).val then k ((C (f y)).xy a) else 0
  have ls := h.ls.lift f g
  exact ⟨(Scalar.total ls (F Prod.fst) (Scalar.branch b.run w.fst (Scalar.zero _))).change
      fun y => (C (f y)).read (j y) Prod.fst,
    (Scalar.total ls (F Prod.snd) (Scalar.branch b.run w.snd (Scalar.zero _))).change
      fun y => (C (f y)).read (j y) Prod.snd⟩

omit g in
theorem shape : ShapeData s P i :=
  let c := Computes.num (n:=fun x => (P x).n (i x)+1)
  ⟨h.size,h.read Sigma.fst (Computes.outer s c) (fun y => y.2) (Computes.inner s c)⟩

#print axioms shape
end CatalogData
end FreeNet.Distributed.Twelve.ShellScale.Code
