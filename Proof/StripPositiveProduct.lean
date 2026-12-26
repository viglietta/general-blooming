import StripPositiveRotation
import SolverBookRegular

noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

def cost (a d s M : ℝ) (n : ℕ) :=
  n * (2*a + (5*d+2*s) * ((2*n+2)*M))

variable {L K : ℕ → Pivot} {n : ℕ} {M a d s R : ℝ} {p q : V}

theorem seq_aux (j : ∀ i < n, Change a d s (L i) (K i))
    (o : ∀ i < n, len (K i).o ≤ M)
    (b : len q + 2*(n:ℝ)*M + M ≤ R) (p : V) :
    sep (path L n p) (path K n q) ≤ sep p q + n * (2*a + (5*d+2*s)*R) := by
  induction n generalizing p q with
  | zero => simp [path]
  | succ n ih =>
    have u := j n (by omega)
    have v := o n (by omega)
    have m := (nonneg _).trans v
    have hd := (sep_nonneg _ _).trans u.axis
    have hs := (abs_nonneg _).trans u.sine
    have b' : len ((K n).move q) + 2*(n:ℝ)*M + M ≤ R := by
      rw [Nat.cast_succ] at b
      linarith only [b,v,radius u.old q]
    have w : sep q (K n).o ≤ R := by
      rw [Nat.cast_succ] at b
      unfold sep
      have z : 0 ≤ (n:ℝ)*M := by positivity
      linarith only [b,v,m,z,sub_le q (K n).o]
    rw [path,path]
    refine (ih (fun i h => j _ (by omega)) (fun i h => o _ (by omega)) b' _).trans ?_
    rw [Nat.cast_succ]
    linarith only [u.step p q,mul_le_mul_of_nonneg_left w
      (show 0 ≤ 5*d + 2*s by positivity)]

theorem product (j : ∀ i < n, Change a d s (L i) (K i))
    (o : ∀ i < n, len (K i).o ≤ M) (b : len q ≤ M) (p : V) :
    sep (path L n p) (path K n q) ≤ sep p q + cost a d s M n :=
  seq_aux j o (q:=q) (R:=(2*n+2)*M) (by linarith only [b]) p

theorem cost_nonneg (ha : 0 ≤ a) (hd : 0 ≤ d) (hs : 0 ≤ s) (hm : 0 ≤ M) (n : ℕ) :
    0 ≤ cost a d s M n := by unfold cost; positivity

theorem cost_mono (ha : 0 ≤ a) (hd : 0 ≤ d) (hs : 0 ≤ s) (hm : 0 ≤ M)
    {m : ℕ} (h : n ≤ m) : cost a d s M n ≤ cost a d s M m := by
  unfold cost
  have r : (n:ℝ) ≤ m := by exact_mod_cast h
  gcongr

theorem cost_linear (e M : ℝ) (n : ℕ) :
    e + cost e e e M n = (1+2*(n:ℝ)+14*n*(n+1)*M)*e := by unfold cost; ring

theorem path_rigid (j : ∀ i < n, UnitTurn (L i)) (p q : V) :
    sep (path L n p) (path L n q) = sep p q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih (fun i h => j i (by omega)),rigid (j n (by omega))]

def place (n : ℕ) (L : ℕ → Pivot) (j : ∀ i < n, UnitTurn (L i)) :
    SaddleShell.Placement where
  f p := coords (path L n (point p))
  cont := by
    suffices ∀ g : SaddleShell.Point → SaddleShell.Point, Continuous g →
        Continuous fun p => coords (path L n (point (g p))) from this _ continuous_id
    clear j
    induction n with
    | zero => exact fun g h => h
    | succ n ih =>
      intro g h
      apply ih (fun p => coords ((L n).move (point (g p))))
      simp only [Pivot.move,coords,add,sm,point,transform,cross,sub]
      fun_prop
  rigid p q := by
    rw [← sep_sq,path_rigid j,sep_sq]
    rfl
  affine p q u := by
    rw [TriangleTree.Book.Attach.Regular.mix_eq,path_mix]
    exact congrArg coords (TriangleTree.Book.Attach.Regular.mix_eq
      (coords (path L n (point p))) (coords (path L n (point q))) u).symm

theorem path_cont {X : Type} [TopologicalSpace X] {g : X → SaddleShell.Point}
    {z : X → ℕ → Pivot}
    (d : ∀ i < n, Continuous (fun t => coords (z t i).d))
    (a : ∀ i < n, Continuous (fun t => coords (z t i).o))
    (s : ∀ i < n, Continuous (fun t => (z t i).sn))
    (c : ∀ i < n, Continuous (fun t => (z t i).cs))
    (h : Continuous g) : Continuous (fun t => coords (path (z t) n (point (g t)))) := by
  induction n generalizing g with
  | zero => exact h
  | succ n ih =>
    refine ih (fun i h => d i (by omega)) (fun i h => a i (by omega))
      (fun i h => s i (by omega)) (fun i h => c i (by omega))
      (g:=fun t => coords ((z t n).move (point (g t)))) ?_
    have hd := d n (by omega)
    have ha := a n (by omega)
    have hs := s n (by omega)
    have hc := c n (by omega)
    have x := hd.fst
    have y := hd.snd.fst
    have u := hd.snd.snd
    have p := ha.fst
    have q := ha.snd.fst
    have v := ha.snd.snd
    simp only [coords] at x y u p q v
    simp only [Pivot.move,coords,add,sm,point,transform,cross,sub]
    fun_prop

#print axioms product
#print axioms place
#print axioms path_cont
end SaddleMount.Strip.Positive
end
