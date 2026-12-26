import SolverShellShiftTracks

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open Rational SaddleKin
open SaddleShell (Point sqDist)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {m n i j : ℕ} {r q t : ℝ} {d : Side} {A B : Rail r} {C : DividerSpine.Chain}
    {K L : Set SaddlePolygon.Point} {P Q : Point}

theorem parallel (h : j < i) (ma : Front.Mounted A C i) (mb : Front.Mounted B C j)
    (pitch : r ≤ DividerSpine.pitch C.n) (a : Front.Sound d A) (b : Front.Sound d B)
    (x : K ⊆ Front.Panel A) (y : L ⊆ Front.Panel B)
    (f : ∀ w, Window.Admits d A q w → Chart m (track d A w K) P)
    (g : ∀ w, Window.Admits d B t w → Chart m (track d B w L) Q)
    (u : Window.Admits d A q .whole) (v : Window.Admits d B t .whole)
    (ord : 2*|t| ≤ r^10 ∨ q = Front.flat d A) :
    (tiny (gapBits m))^2 ≤ sqDist P Q := by
  have choose : ∃ w z, Window.Admits d A q w ∧ Window.Admits d B t z ∧
      (z = .small ∨ w = .finish) := by
    rcases ord with e|e
    · exact ⟨.whole,.small,u,Window.small_iff.mpr e,.inl rfl⟩
    exact ⟨.finish,.whole,(Window.finish_iff a).mpr e,v,.inr rfl⟩
  obtain ⟨w,z,e,l,k⟩ := choose
  apply gap (f w e) (g z l)
  rintro _ ⟨p,hp,s,hs,rfl⟩ _ ⟨p',hp',s',hs',rfl⟩ eq
  have o : 2*|p'| ≤ r^10 ∨ p = Front.flat d A := by
    rcases k with rfl|rfl
    · exact .inl (Window.small_iff.mp hp')
    exact .inr ((Window.finish_iff a).mp hp)
  have mEq : Front.move d A p s = Front.move d B p' s' := congrArg point eq
  have t := Front.separate h ma mb pitch a b (x hs) (y hs') (Window.lower a hp) o
    (congrArg d.Y mEq)
  rw [mEq,sub_self] at t
  linarith only [a.pos,t]

variable {I : SingleCut.Instance n} {Z : Scheme I}
    {S : Scale I (front (bound I)) (lever (bound I))}
    {dial : Blade I → ℝ} {x y : SaddlePolygon.Point}

theorem left_whole (stage : Front.Stage Z S dial) (i : Row I) :
    Window.Admits .left ((Z.board S).row i) (dial (.inl i)) .whole :=
  (Window.whole_iff (Front.soundL Z S i)).mpr
    ⟨Front.stage_lo Z S stage _,(Front.allowedL Z S stage i).2⟩

theorem right_whole (stage : Front.Stage Z S dial) (i : Col I) :
    Window.Admits .right ((Z.board S).col i) (dial (.inr i)) .whole :=
  (Window.whole_iff (Front.soundR Z S i)).mpr
    ⟨Front.stage_lo Z S stage _,(Front.allowedR Z S stage i).2⟩

def bladePoint (Z : Scheme I) (S : Scale I (front (bound I)) (lever (bound I)))
    (dial : Blade I → ℝ) (i : Blade I) (x : SaddlePolygon.Point) :=
  coords (Front.put Z S dial i x)

#print axioms parallel
#print axioms right_whole
end FreeNet.Distributed.Twelve.ShellScale.Local
