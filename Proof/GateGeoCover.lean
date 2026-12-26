import GateGeoHull
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word}

open Set
variable {k : ℕ}

theorem dot_smul (u v : Env k) (t : ℝ) :
    Compile.dot u (t • v) = t * Compile.dot u v := by
  simp only [Compile.dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cone_smul (A : Set (Env k)) (v : Env k) {t : ℝ} (h : 0 < t) :
    cone A (t • v) ↔ cone A v := by simp [cone,dot_smul,mul_nonneg_iff_of_pos_left h]

theorem normalize {w : Env 4} (h : 0 < w 0) : ∃ p, w = w 0 • tag p := by
  refine ⟨(w 1/w 0,w 2/w 0,w 3/w 0),?_⟩
  funext i
  fin_cases i <;> simp [tag,mul_div_cancel₀ _ h.ne']

def unit : Env 4 := ray 1 0

@[simp] theorem unit_eval (w : Env 4) : Compile.dot unit w = w 0 := by
  rw [commute,unit,rd]
  simp [Compile.dot]

@[simp] theorem cone_union (A B : Set (Env k)) (v : Env k) :
    cone (A ∪ B) v ↔ cone A v ∧ cone B v := by simp [cone,or_imp,forall_and]

theorem point_positive (A : Set (Env 4)) (B : Set (Env 4)) :
    positive A ({unit} ∪ B) ↔ ∃ x, cone A (tag x) ∧ ∀ b ∈ B, 0 < Compile.dot b (tag x) := by
  constructor
  · rintro ⟨w,p,v⟩
    have q : 0 < w 0 := by simpa using v unit (Or.inl rfl)
    obtain ⟨x,h⟩ := normalize q
    refine ⟨x,(cone_smul A _ q).mp (h ▸ p),?_⟩
    intro b l
    have e := v b (Or.inr l)
    rw [h,dot_smul] at e
    exact pos_of_mul_pos_right e q.le
  rintro ⟨x,p,v⟩
  refine ⟨tag x,p,?_⟩
  rintro b (rfl|l)
  · simp [tag]
  exact v _ l

theorem hit (A B : Set Point) (h : A.Finite) (g : B.Finite) :
    positive (hullRows A ∪ hullRows B) {unit} ↔
    (convexHull ℝ A ∩ convexHull ℝ B).Nonempty := by
  have e := point_positive (hullRows A ∪ hullRows B) ∅
  simpa [hull_iff h,hull_iff g,Set.Nonempty] using e

theorem cover (A B C : Set Point) (h : A.Finite) (g : B.Finite) (d : C.Finite) :
    (∀ v ∈ hullRows C, ¬ positive (hullRows A ∪ hullRows B) ({unit} ∪ {-v})) ↔
    convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ C := by
  have e (v : Env 4) : positive (hullRows A ∪ hullRows B) ({unit} ∪ {-v}) ↔
      ∃ x, (x ∈ convexHull ℝ A ∧ x ∈ convexHull ℝ B) ∧ Compile.dot v (tag x) < 0 := by
    rw [point_positive]
    simp [hull_iff h,hull_iff g,Compile.dot,Finset.sum_neg_distrib]
  simp only [e,Set.subset_def,Set.mem_inter_iff,hull_iff d,cone,not_exists,not_and,not_lt]
  exact ⟨fun m x c v t => m v t x c,fun m v t x c => m x c v t⟩

theorem Row.unit (s : X → Word) : Row s (fun _ => Gate.unit) :=
  Row.ray (RealQ.one _) (Row.zero _ 3)

variable {A B C : X → Set Point}

theorem Cloud.hit (h : Cloud s A) (g : Cloud s B) :
    Can s (fun x => (convexHull ℝ (A x) ∩ convexHull ℝ (B x)).Nonempty) :=
  (Rows.positive (h.hull.union g.hull) (Rows.single (Row.unit s))).change
    fun x => Gate.hit _ _ (h.finite x) (g.finite x)

theorem Cloud.cover (h : Cloud s A) (g : Cloud s B) (d : Cloud s C) :
    Can s (fun x => convexHull ℝ (A x) ∩ convexHull ℝ (B x) ⊆ convexHull ℝ (C x)) :=
  (d.hull.all (fun x v => ¬ positive (hullRows (A x) ∪ hullRows (B x)) ({unit} ∪ {-v}))
    (fun _ a _ l _ => (Rows.positive ((h.hull.union g.hull).lift a)
      ((Rows.single (Row.unit _)).union (Rows.single l.neg))).no)).change
    fun x => Gate.cover _ _ _ (h.finite x) (g.finite x) (d.finite x)

theorem Cloud.subset (h : Cloud s A) (g : Cloud s B) :
    Can s (fun x => convexHull ℝ (A x) ⊆ convexHull ℝ (B x)) :=
  (h.cover h g).change fun _ => by simp

#print axioms Cloud.cover
end ContinuousBlooming.Drawings.Integer.Gate
end
