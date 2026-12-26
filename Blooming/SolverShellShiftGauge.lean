import SolverShellShiftOrdered

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open Rational SaddleKin
open SaddleShell (Point sqDist)
open scoped Classical
set_option maxHeartbeats 100000
set_option synthInstance.maxSize 512

variable {m n i j : ℕ} {r q t : ℝ} {d : Side} {A B : Rail r} {C : DividerSpine.Chain}
    {K L : Set SaddlePolygon.Point} {P Q : Point}

@[irreducible] def Reserved (m : ℕ) (P Q : Point) : Prop :=
  (tiny (gapBits m))^2 ≤ sqDist P Q

def Gauge (m : ℕ) (d : Side) (A : Rail r) (K : Set SaddlePolygon.Point) (q : ℝ) (P : Point) :=
  ∀ w, Window.Admits d A q w → Chart m (track d A w K) P

theorem reserve (h : j < i) (ma : Front.Mounted A C i) (mb : Front.Mounted B C j)
    (pitch : r ≤ DividerSpine.pitch C.n) (a : Front.Sound d A) (b : Front.Sound d B)
    (x : K ⊆ Front.Panel A) (y : L ⊆ Front.Panel B)
    (f : Gauge m d A K q P) (g : Gauge m d B L t Q)
    (u : Window.Admits d A q .whole) (v : Window.Admits d B t .whole)
    (ord : 2*|t| ≤ r^10 ∨ q = Front.flat d A) :
    Reserved m P Q := by
  unfold Reserved
  exact parallel h ma mb pitch a b x y f g u v ord

variable {I : SingleCut.Instance n} {Z : Scheme I}
    {S : Scale I (front (bound I)) (lever (bound I))}
    {x : SaddlePolygon.Point}

theorem row_gauge (s : Sampled (Z.board S)) (dial : Blade I → ℝ) (i : Row I)
    (hx : x ∈ Front.blade Z S (.inl i)) :
    Gauge (capacity (bound I)) .left ((Z.board S).row i) (Front.blade Z S (.inl i))
      (dial (.inl i)) (bladePoint Z S dial (.inl i) x) := by
  intro w hw
  simp only [bladePoint,Front.put,Sum.elim_inl]
  exact row_chart (i:=i) s hw hx

theorem col_gauge (s : Sampled (Z.board S)) (dial : Blade I → ℝ) (i : Col I)
    (hx : x ∈ Front.blade Z S (.inr i)) :
    Gauge (capacity (bound I)) .right ((Z.board S).col i) (Front.blade Z S (.inr i))
      (dial (.inr i)) (bladePoint Z S dial (.inr i) x) := by
  intro w hw
  simp only [bladePoint,Front.put,Sum.elim_inr]
  exact col_chart (i:=i) s hw hx

#print axioms reserve
#print axioms row_gauge
#print axioms col_gauge
end FreeNet.Distributed.Twelve.ShellScale.Local
