import StripPositiveFront
noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell (Point UnitRange sqDist)
open SaddleShell.DividerMotion (Initial Active Joint Shallow Tree Plate)
open Real
variable {n : ℕ} {I : SingleCut.Instance n} {r D ε M μ t η u : ℝ}
    {Z : Scheme I} {S : Scale I r D}

theorem apart {P Q X Y : Point} {a b : ℝ} (hη : 0 ≤ η)
    (p : sep (point P) (point X) ≤ a) (q : sep (point Q) (point Y) ≤ a)
    (c : b^2 ≤ sqDist X Y) (d : η + 2*a ≤ b) : η^2 ≤ sqDist P Q := by
  have j : |b| ≤ sep (point X) (point Y) := by
    apply (sq_le_sq₀ (abs_nonneg _) (sep_nonneg _ _)).mp
    rw [sq_abs,sep_sq]
    exact c
  have l := (le_abs_self _).trans j
  rw [sep_comm] at p
  have g : η ≤ sep (point P) (point Q) := by
    linarith only [p,q,l,d,triangle (point X) (point P) (point Y),
      triangle (point P) (point Q) (point Y)]
  exact (pow_le_pow_left₀ hη g 2).trans_eq (sep_sq (point P) (point Q))

theorem dock_error {F G : Frame} {P Q : Point}
    (a : sep F.origin G.origin ≤ ε) (d : sep F.x G.x ≤ ε)
    (b : len G.origin ≤ M) (q : len (point Q) ≤ M) :
    (F.basis P).1 - (G.basis Q).1 ≤ sep (point P) (point Q) + (1+2*M)*ε := by
  let U := sub (point P) F.origin
  let V := sub (point Q) G.origin
  have e : (F.basis P).1 - (G.basis Q).1 =
      dot F.x (sub U V) + dot (sub F.x G.x) V := by
    change dot F.x U - dot G.x V = _
    simp only [dot,sub]
    ring
  have c : sep U V ≤ sep (point P) (point Q) + ε :=
    (minus _ _ _ _).trans (add_le_add le_rfl a)
  have z : len V ≤ 2*M := (sub_le _ _).trans (by rw [two_mul]; exact add_le_add q b)
  have w := (le_abs_self _).trans (dot_le F.x (sub U V))
  rw [unit_len F.sx,one_mul] at w
  have j := (le_abs_self _).trans (dot_le (sub F.x G.x) V)
  have u := mul_le_mul d z (nonneg _) ((sep_nonneg _ _).trans d)
  rw [e]
  exact (add_le_add (w.trans c) (j.trans u)).trans (le_of_eq (by ring))

theorem dock_apart {P Q : Point} {F : DockBasis} (hη : 0 ≤ η)
    (p : (F.basis P).1 = 0) (q : (F.basis Q).1 ≤ -η) :
    η^2 ≤ sqDist P Q := by
  rw [← F.rigid,sqDist,p]
  have e := pow_le_pow_left₀ hη (show η ≤ 0-(F.basis Q).1 by linarith only [q]) 2
  exact e.trans (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg le_rfl (sq_nonneg _)) (sq_nonneg _))

structure Budget (Z : Scheme I) (S : Scale I r D) (ε M η : ℝ) : Prop where
  pos : 0 < η
  small : ε ≤ 1
  shallow : 60*((groups I:ℝ)+1)*ε ≤ 1
  fit : CoordsFit Z S M
  away : η + drift I ε M + (1+2*M)*ε ≤ 1
  gap : ∀ q, Front.Stage Z S q → ∀ i j, i ≠ j → ¬ Z.link i j → ¬ Z.link j i →
    ∀ x ∈ Z.zone S i, ∀ y ∈ Z.zone S j,
      (η + 2 * drift I ε M)^2 ≤ sqDist (Z.spatial S q i x) (Z.spatial S q j y)

def Traced (Z : Scheme I) (S : Scale I r D) (ε : ℝ) (i : Tile I) (P : Point) :=
  ∃ x ∈ Z.zone S i, sep (point P) (point (Z.spatial S (homeAt I r) i x)) ≤ ε

namespace Setup
variable (B : Setup Z S ε M) (A : Script Z S) (b : Budget Z S ε M η)

def move (t u : ℝ) (i : Tile I) (P : Point) :=
  SaddleShell.DividerMotion.run t false u (B.walk A i) P

include b in
theorem clear (h : u ∈ UnitRange) (g : Front.Stage Z S (A.q u))
    {i j : Tile I} (ne : i ≠ j) (v : ¬ Z.link i j) (w : ¬ Z.link j i)
    {P Q : Point} (p : Traced Z S ε i P) (q : Traced Z S ε j Q) :
    η^2 ≤ sqDist (B.move A t u i P) (B.move A t u j Q) := by
  obtain ⟨x,hx,kx⟩ := p
  obtain ⟨y,hy,ky⟩ := q
  exact apart b.pos.le (B.front A (t:=t) h g b.fit hx kx)
    (B.front A (t:=t) h g b.fit hy ky) (b.gap _ g _ _ ne v w _ hx _ hy) le_rfl

include b in
theorem dock (h : u ∈ UnitRange) (g : Front.Stage Z S (A.q u))
    {i : Tile I} (ne : i ≠ Scheme.root I)
    {P : Point} (p : Traced Z S ε i P) :
    ((B.F (Scheme.root I)).basis (B.move A t u i P)).1 ≤ -η := by
  change (B.chart.basis _).1 ≤ -η
  rw [B.rootFirst]
  obtain ⟨x,hx,kx⟩ := p
  have z := B.front A (t:=t) h g b.fit hx kx
  have a := Z.off_dock S (A.q u) ne hx
  have e := dock_error (P:=B.move A t u i P) B.dockPoint B.dockNormal
    B.dockSize (b.fit (A.q u) _ _ hx)
  unfold move at *
  linarith only [z,e,a,b.away]

#print axioms clear
#print axioms dock
end Setup
end SaddleMount.Strip.Positive
end
