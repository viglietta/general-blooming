import GateGeoPolarCost
import CoordSeparation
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
variable {k : ℕ} {A B : Set (Env k)}

def positive (A B : Set (Env k)) := ∃ w, cone A w ∧ ∀ b ∈ B, 0 < Compile.dot b w

theorem cone_zero (A : Set (Env k)) : cone A 0 := by simp [cone,Compile.dot]

theorem dot_add (x y z : Env k) :
    Compile.dot x (y+z) = Compile.dot x y + Compile.dot x z := by
  simp [Compile.dot,mul_add,Finset.sum_add_distrib]

theorem positive_spec (h : B.Finite) :
    positive A B ↔ ∀ b ∈ B, fail (A ∪ B) (-b) := by
  have e (b w : Env k) : Compile.dot (-b) w < 0 ↔ 0 < Compile.dot b w := by
    simp [Compile.dot,Finset.sum_neg_distrib]
  constructor
  · rintro ⟨w,t,r⟩ b c
    refine ⟨w,?_,(e _ _).mpr (r _ c)⟩
    rintro a (p|p)
    · exact t _ p
    exact (r _ p).le
  intro l
  have g (S : Set (Env k)) (f : S.Finite) (u : S ⊆ B) : positive (A ∪ B) S := by
    induction S, f using Set.Finite.induction_on with
    | empty => exact ⟨0,cone_zero _,by simp⟩
    | @insert a S _ _ ih =>
      obtain ⟨w,p,r⟩ := l a (u (mem_insert a _))
      obtain ⟨z,t,y⟩ := ih ((subset_insert _ _).trans u)
      refine ⟨w+z,fun v h => by rw [dot_add];exact add_nonneg (p v h) (t v h),?_⟩
      intro b c
      rw [dot_add]
      have m : b ∈ A ∪ B := Or.inr (u c)
      rcases c with rfl|c
      · exact add_pos_of_pos_of_nonneg ((e _ _).mp r) (t _ m)
      exact add_pos_of_nonneg_of_pos (p _ m) (y _ c)
  obtain ⟨w,p,r⟩ := g _ h Subset.rfl
  exact ⟨w,fun _ h => p _ (Or.inl h),r⟩

theorem Rows.positive {A B : X → Set (Env k)} (a : Rows s A) (b : Rows s B) :
    Can s (fun x => Gate.positive (A x) (B x)) :=
  (b.all (fun x v => Gate.fail (A x ∪ B x) (-v)) (fun _ u _ p _ =>
    Rows.fail ((a.union b).lift u) p.neg)).change fun x => (positive_spec (b.finite x)).symm

def Coord (s : X → Word) (p : X → Point) :=
  RealQ s (fun x => (p x).1) ∧ RealQ s (fun x => (p x).2.1) ∧ RealQ s (fun x => (p x).2.2)

abbrev Cloud (s : X → Word) (A : X → Set Point) := Scan Coord s A

variable {p q : X → Point} {S T : X → Set Point}

theorem Coord.lift (h : Coord s p) {f : Y → X} (u : Computes t (fun y => s (f y))) :
    Coord t (fun y => p (f y)) := ⟨h.1.lift u,h.2.1.lift u,h.2.2.lift u⟩

theorem Coord.equal (h : Coord s p) (g : Coord s q) : Can s (fun x => p x = q x) :=
  ((h.1.eq g.1).both ((h.2.1.eq g.2.1).both (h.2.2.eq g.2.2))).change fun _ =>
    ⟨fun e => Prod.ext e.1 (Prod.ext e.2.1 e.2.2),fun e => by simp [e]⟩

theorem Coord.distance (h : Coord s p) (g : Coord s q) :
    RealQ s (fun x => sqDist (p x) (q x)) :=
  (((h.1.sub g.1).pow 2).add ((h.2.1.sub g.2.1).pow 2)).add ((h.2.2.sub g.2.2).pow 2)

theorem Cloud.single (h : Coord s p) : Cloud s (fun x => {p x}) :=
  Scan.singleton (fun _ u => h.lift u)

theorem Cloud.member (h : Cloud s S) (a : Coord s p) : Can s (fun x => p x ∈ S x) :=
  (h.some (fun x y => p x = y) (fun _ u _ w _ => (a.lift u).equal w)).change fun _ => by simp

theorem Cloud.inter (h : Cloud s S) (g : Cloud s T) : Cloud s (fun x => S x ∩ T x) :=
  h.restrict (fun x p => p ∈ T x) (fun _ u _ w => Cloud.member (g.lift u) w)
    (fun _ u w => w.lift u)

def tag (p : Point) : Env 4 := ![1,p.1,p.2.1,p.2.2]
def form (b : ℝ) (p : Point) : Env 4 := ![b,p.1,p.2.1,p.2.2]
def hullRows (A : Set Point) := polar 4 (tag '' A)

theorem eval_tag (p : Point) (v : Env 4) :
    Compile.dot (tag p) v = Separation.eval (v 1,v 2,v 3) (v 0) p := by
  simp [Compile.dot,Fin.sum_univ_succ,tag,Separation.eval]
  ring

theorem hull_iff {S : Set Point} (h : S.Finite) (p : Point) :
    p ∈ convexHull ℝ S ↔ cone (hullRows S) (tag p) := by
  rw [Separation.mem_iff h,hullRows,polar_spec _ (h.image _)]
  simp only [cone,Set.forall_mem_image,eval_tag]
  exact ⟨fun r v => r _ _,fun r c b => r (form b c)⟩

theorem Coord.tag (h : Coord s p) : Row s (fun x => Gate.tag (p x)) := by
  intro i
  fin_cases i
  · exact RealQ.one _
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem Cloud.hull (h : Cloud s S) : Rows s (fun x => hullRows (S x)) :=
  Rows.polar (h.image (K:=Row) (fun _ => tag) (fun _ _ _ w => w.tag))

theorem Cloud.inside (h : Cloud s S) (a : Coord s p) :
    Can s (fun x => p x ∈ convexHull ℝ (S x)) :=
  (h.hull.cone a.tag).change fun x => (hull_iff (h.finite x) _).symm

#print axioms Rows.positive
#print axioms Cloud.inside
end ContinuousBlooming.Drawings.Integer.Gate
end
