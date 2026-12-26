import CompactRelay
import SparseIncidenceBounds
import AssemblyStatic
import FiniteDrawingRows

noncomputable section
namespace FreeNet.CompactTransfer
open SaddleShell Complexity Bridge Source.Marked

variable {n : ℕ} (I : SingleCut.Instance n)

abbrev E := CompactRelay.Edge (net I)
abbrev V := CompactRelay.Row (net I)
def G : Network (E I) (V I) := CompactRelay.net (net I)
def j₀ : V I := .inl (selector I)
def a : E I → Bool := CompactRelay.copy (net I) (start I)

theorem hs (j : V I) : ((G I).gate j).simple := CompactRelay.simple (net I) (gates I) j
theorem hp : (G I).protectedOR := CompactRelay.protectedOR (net I) (protected_or_net I)
theorem ha : (G I).legal (a I) := CompactRelay.legal (net I) (initial I)

theorem unary : ∃ i, (G I).gate (j₀ I) = .unary i :=
  ⟨CompactRelay.read (net I) (selector I) (Source.pin (selector I).1 .anchor),rfl⟩

theorem occurrence (i : E I) :
    Nat.card {j // (((G I).gate j).band i).isSome = true} ≤ 3 :=
  CompactRelay.degree (net I) i

theorem tests (x : Pin (E I) (V I)) (hx : x ∉ Network.badLabels (E I) (V I)) :
    (G I).testedAt (j₀ I) x ≤ 6 :=
  (G I).testedAt_sharp (j₀ I) (occurrence I) (unary I) x hx

theorem left_tests (l : L (E I)) (hv : l ≠ .v) (hw : l ≠ .w) :
    Nat.card ((G I).rowsAt (j₀ I) l) ≤ 6 :=
  (G I).rowsAt_le (j₀ I) (occurrence I) l hv hw

theorem right_tests (k : R (V I)) (hg : k ≠ .g) (hp' : k ≠ .p) (hq : k ≠ .q) :
    Nat.card ((G I).colsAt (j₀ I) k) ≤ 5 :=
  (G I).colsAt_sharp (j₀ I) (unary I) k hg hp' hq

theorem reach :
    Relation.ReflTransGen (Flip (G I).legal) (a I) (fun _ => true) ↔ I.canReverse := by
  have h := CompactRelay.reach_iff (net I) (start I) (fun _ => true)
  rw [CompactRelay.finish] at h
  exact h.trans (Source.Marked.reach_iff I)

def pattern := builtPattern (G I) (j₀ I) (ha I)
abbrev F := (pattern I).family (hs I) (ha I)
abbrev C := (pattern I).cuts (hs I) (ha I)
abbrev fit := (pattern I).fit (hs I) (ha I)
abbrev attachment := (pattern I).attachment (hs I) (ha I)
def W := (fit I).dock (attachment I)
abbrev drawing := FiniteDrawing.rows (W I)

theorem strict : StrictDrawing (C I) (W I).draw :=
  strict_drawing (W I) (fit I).flat_safe

theorem ball :
    ∃ b : Metric.closedBall center3 (1/2) ≃ₜ (F I).solid,
    ∃ s : Metric.sphere center3 (1/2) ≃ₜ (F I).skin,
      ∀ P, (s P : Point) = (b ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point) :=
  (F I).geometric_ball

theorem bloom_spec (r : ContactPolicy) : Nonempty (Bloom (W I) r) ↔ I.canReverse :=
  ((fit I).bloom_iff (attachment I) (hs I) (hp I) (ha I) r).trans (reach I)

theorem drawing_bloom (r : ContactPolicy) :
    Nonempty (FiniteDrawing.Motion (drawing I) r) ↔ Nonempty (Bloom (W I) r) :=
  (FiniteDrawing.rows_valid (W I)).correct (fit I).flat_safe r

theorem drawing_spec (r : ContactPolicy) :
    Nonempty (FiniteDrawing.Motion (drawing I) r) ↔ I.canReverse :=
  (drawing_bloom I r).trans (bloom_spec I r)

def interpreted (r : ContactPolicy) : Language :=
  Source.Wire.recorded (fun i => Nonempty (FiniteDrawing.Motion (drawing i.2) r))

theorem interpreted_complete (r : ContactPolicy) :
    TapeSpace.InPSPACE (interpreted r) ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A (interpreted r) :=
  Source.Table.complete _ (fun i => drawing_spec i.2 r)

theorem interpreted_exact (r : ContactPolicy) :
    interpreted r (Source.Wire.wiring I) ↔ Nonempty (FiniteDrawing.Motion (drawing I) r) :=
  (Source.Wire.recorded_iff I _ (fun i => drawing_spec i.2 r)).trans (drawing_spec I r).symm

theorem interpreted_bloom (r : ContactPolicy) :
    interpreted r (Source.Wire.wiring I) ↔ Nonempty (Bloom (W I) r) :=
  (interpreted_exact I r).trans (drawing_bloom I r)

theorem interpreted_spec (r : ContactPolicy) :
    interpreted r = fun w => Source.Table.canonical w ∧ Source.Wire.tableReach w :=
  Source.Table.recorded_spec _ (fun i => drawing_spec i.2 r)

theorem decision :
    ∃ M : Machine, TapeSpace.PolynomialSpaceMachine M ∧
      (∀ r : ContactPolicy, ∀ w, Accepts M w ↔ interpreted r w) ∧
      ∀ i : NCLWord.Input, ∀ r : ContactPolicy,
        (Accepts M (Source.Wire.wiring i.2) ↔ Nonempty (Bloom (W i.2) r)) ∧
        (Accepts M (Source.Wire.wiring i.2) ↔ Nonempty (FiniteDrawing.Motion (drawing i.2) r)) := by
  obtain ⟨M,h,ok⟩ := Source.Table.canonical_complete.1
  have all (r : ContactPolicy) (w : Word) : Accepts M w ↔ interpreted r w := by
    rw [interpreted_spec r]
    exact (ok w).symm
  exact ⟨M,h,all,fun i r => ⟨(all r _).trans (interpreted_bloom i.2 r),
    (all r _).trans (interpreted_exact i.2 r)⟩⟩

theorem reduction (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Word → NCLWord.Input, PolyTime (fun w => Source.Wire.wiring (i w).2) ∧
      ∀ w, ∀ r : ContactPolicy,
        (A w ↔ interpreted r (Source.Wire.wiring (i w).2)) ∧
        (A w ↔ Nonempty (Bloom (W (i w).2) r)) ∧
        (A w ↔ Nonempty (FiniteDrawing.Motion (drawing (i w).2) r)) := by
  obtain ⟨i,time,ok⟩ := TwoRows.signed_hard A h
  refine ⟨i,Source.Wire.output_poly (i:=i) time,fun w r => ?_⟩
  have ans := (ok w).trans (drawing_spec (i w).2 r).symm
  exact ⟨ans.trans (interpreted_exact (i w).2 r).symm,
    ans.trans (drawing_bloom (i w).2 r),ans⟩

#print axioms tests
#print axioms strict
#print axioms ball
#print axioms interpreted_complete
#print axioms decision
#print axioms reduction
end FreeNet.CompactTransfer
