import WeldCost
import CompilePairMachine

noncomputable section
namespace Welded
open SaddleShell FiniteDrawing FiniteDrawing.Occurrence FiniteDrawing.Compile Sweep
open ContinuousBlooming.Drawings.Integer
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

abbrev Vars (f : File) := Wire (embed f)
abbrev node (f : File) := number (embed f)
abbrev At (f : File) := Mark (Vars f) 18

def innerTest (f : File) (i : Rows f) (p : At f) : Block (Vars f) 18 :=
  allFin (embed f).length fun k =>
    if k = i then trueF else if seam f i k then trueF else
      .neg (insideTest (pinned (embed f) false k) p)

def clearPair (f : File) (i j : Rows f) : QF (Vars f) :=
  bindSix fun p q u _ _ _ =>
    imp (graphTest (pinned (embed f) false i) (moving (embed f) i) p u)
      (imp (graphTest (pinned (embed f) false j) (moving (embed f) j) q u)
        (imp (innerTest f i p) (imp (innerTest f j q) (agree p q))))

def clearFormula (f : File) : QF (Vars f) :=
  allFin (embed f).length fun i => allFin (embed f).length (clearPair f i)

theorem inner_ok (f : File) (y : Positions f) (w : Env 18) (i : Rows f) (p : At f) :
    holds (Line.ev (lift (embed f) y) w) (innerTest f i p) ↔
    inner f i (xyz (Line.ev (lift (embed f) y) w) p) := by
  rw [innerTest,allFin_ok,inner]
  apply forall_congr'
  intro k
  have h : holds (Line.ev (lift (embed f) y) w) (insideTest (pinned (embed f) false k) p) ↔
      xyz (Line.ev (lift (embed f) y) w) p ∈ polygon (Binary.data (embed f)) k := by
    rw [← inside_iff, inside_ok]
    change inside (embed f) (view (lift (embed f) y) (embed f) (pinned (embed f) false)) k _ ↔ _
    rw [pinned_view]
    rfl
  by_cases a : k = i
  · simp [a,trueF]
  by_cases b : seam f i k
  · simp [a,b,trueF]
  simp only [a,b,ite_false,neg_ok,h,false_or,imp_false]
  rfl

theorem graph_read (f : File) (y : Positions f) (w : Env 18) (i : Rows f) (p u : At f) :
    holds (Line.ev (lift (embed f) y) w)
      (graphTest (pinned (embed f) false i) (moving (embed f) i) p u) ↔
    Separation.Graph (start (embed f) i) (y i)
      (xyz (Line.ev (lift (embed f) y) w) p) (xyz (Line.ev (lift (embed f) y) w) u) := by
  rw [graph_ok]
  change Separation.Graph (view (lift (embed f) y) (embed f) (pinned (embed f) false) i)
    ((file (embed f)).read (lift (embed f) y) i) _ _ ↔ _
  rw [pinned_view,recover]
  rfl

theorem clear_ok (f : File) (y : Positions f) :
    holds (Poly.ev (lift (embed f) y)) (clearFormula f) ↔ clear f y := by
  simp only [clearFormula,allFin_ok,clear,clearPair]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [six_ok _ _ (fun p q u _ _ _ =>
    Separation.Graph (start (embed f) i) (y i) p u →
    Separation.Graph (start (embed f) j) (y j) q u →
    inner f i p → inner f j q → p = q)
      (by intros; simp only [imp_ok,graph_read,inner_ok,agree_ok]; rfl)]
  exact ⟨fun h p q u => h p q u 0 0 0,fun h p q u _ _ _ => h p q u⟩
end Welded
end
