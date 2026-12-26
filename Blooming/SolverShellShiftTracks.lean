import SolverShellShiftCharts

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open Rational SaddleKin
open SaddleShell (Point)
open DividerTree (Support)
open scoped Classical
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 512

variable {m n : ℕ} {r q : ℝ} {d : Side} {R : Rail r} {w : Window}
    {K : Set SaddlePolygon.Point} {x : SaddlePolygon.Point} {A : DividerSpine.Sheet}

theorem push {P : Point} {U T : Set Point} (a : Chart m U P) (h : U ⊆ T) : Chart m T P := by
  obtain ⟨X,f,p,g,s,v,e⟩ := a
  exact ⟨X,f,p,g,s,fun z hz => h (v z hz),e⟩

def track (d : Side) (R : Rail r) (w : Window) (K : Set SaddlePolygon.Point) : Set Point :=
  {P | ∃ q, Window.Admits d R q w ∧ ∃ y ∈ K, coords (Front.move d R q y) = P}

theorem track_chart (a : Vertices m A) (h : A.region = K)
    (e : ∀ y, A.world y = coords (Front.move d R 0 y))
    (H : Front.Sound d R) (p : Parameters m d R)
    (v : Window.Admits d R q w) (hx : x ∈ K) :
    Chart (60*m+80) (track d R w K) (coords (Front.move d R q x)) := by
  have t (l : ℝ) (y) : coords (Front.rotate d R l (point (A.world y))) =
      coords (Front.move d R l y) := by
    simp only [e,Front.move,Front.rotate,turn_origin,point,coords]
  have u := moving a (show x ∈ A.region by rw [h]; exact hx) H p v
  rw [t] at u
  apply push u
  rintro _ ⟨l,hl,y,hy,rfl⟩
  exact ⟨l,hl,y,by rw [← h]; exact hy,(t l y).symm⟩

def capacity (b : ℕ) := 60*(25000*Rational.budget b)+80

variable {I : SingleCut.Instance n} {Z : Scheme I}
    {S : Scale I (front (bound I)) (lever (bound I))}

theorem vertex_data (s : Sampled (Z.board S)) (i : Tile I) :
    Vertices (25000*Rational.budget (bound I)) (Z.sheet S 0 i) := by
  intro j
  rw [Z.world_eq]
  exact spatial_zero s 0 i j

def baseSet (Z : Scheme I) (S : Scale I (front (bound I)) (lever (bound I)))
    (p : Support (groups I)) : Set Point :=
  Z.spatial S 0 (.inl p) '' Z.support S p

theorem support_chart (s : Sampled (Z.board S)) {p : Support (groups I)}
    (hx : x ∈ Z.support S p) :
    Chart (capacity (bound I)) (baseSet Z S p) (Z.spatial S 0 (.inl p) x) := by
  have a := still (vertex_data s (.inl p)) (x:=x) (by rw [Z.region_eq]; exact hx)
  rw [Z.world_eq] at a
  apply push a
  rintro _ ⟨y,hy,rfl⟩
  rw [Z.region_eq] at hy
  exact ⟨y,hy,(Z.world_eq S 0 (.inl p) y).symm⟩

theorem row_chart (s : Sampled (Z.board S)) {i : Row I}
    (v : Window.Admits .left ((Z.board S).row i) q w)
    (hx : x ∈ Front.blade Z S (.inl i)) :
    Chart (capacity (bound I)) (track .left ((Z.board S).row i) w (Front.blade Z S (.inl i)))
      (coords (Front.move .left ((Z.board S).row i) q x)) := by
  have e (y) : (Z.sheet S 0 (.inr (.inl i))).world y =
      coords (Front.move .left ((Z.board S).row i) 0 y) := by
    simp only [Z.world_eq,Scheme.spatial,Front.put,Sum.elim_inr,Sum.elim_inl,Pi.zero_apply]
  exact track_chart (vertex_data s (.inr (.inl i))) (Z.region_eq S 0 _) e (Front.soundL Z S i)
    (dial_parameters .left (radius _) (strip_left Z S i).rail) v hx

theorem col_chart (s : Sampled (Z.board S)) {i : Col I}
    (v : Window.Admits .right ((Z.board S).col i) q w)
    (hx : x ∈ Front.blade Z S (.inr i)) :
    Chart (capacity (bound I)) (track .right ((Z.board S).col i) w (Front.blade Z S (.inr i)))
      (coords (Front.move .right ((Z.board S).col i) q x)) := by
  have e (y) : (Z.sheet S 0 (.inr (.inr i))).world y =
      coords (Front.move .right ((Z.board S).col i) 0 y) := by
    simp only [Z.world_eq,Scheme.spatial,Front.put,Sum.elim_inr,Pi.zero_apply]
  exact track_chart (vertex_data s (.inr (.inr i))) (Z.region_eq S 0 _) e (Front.soundR Z S i)
    (dial_parameters .right (radius _) (strip_right Z S i).rail) v hx

#print axioms support_chart
#print axioms row_chart
#print axioms col_chart
end FreeNet.Distributed.Twelve.ShellScale.Local
