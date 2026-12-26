import PreparedGrid
import QuantUnit

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane TriangleTree.Deform Grid

theorem direction_bound {a b c d : R} {m p : ℕ}
    (ea : len a ≤ (2:ℝ)^(2*m)) (eb : len b ≤ (2:ℝ)^(2*m))
    (ec : len c ≤ (2:ℝ)^(2*m)) (ed : len d ≤ (2:ℝ)^(2*m))
    (h : step (3*p) ≤ |triple a b c|) (k : step (3*p) ≤ |triple a b d|) :
    crossR a b ≠ 0 ∧ crossR a c ≠ 0 ∧ crossR b d ≠ 0 ∧
    step (6*m+6*p) ≤ |triple (direction (crossR a b)) (direction (crossR a c))
      (direction (crossR b d))| := by
  have t : triple (crossR a b) (crossR a c) (crossR b d) ≠ 0 := by
    rw [target_determinant]
    exact mul_ne_zero (abs_pos.mp ((step_pos _).trans_le h)) (abs_pos.mp ((step_pos _).trans_le k))
  have e : crossR a b ≠ 0 := by
    intro z
    apply t
    rw [z]
    simp [triple,inner]
  have f : crossR a c ≠ 0 := by
    intro z
    apply t
    rw [z]
    simp [triple,crossR,inner]
  have g : crossR b d ≠ 0 := by
    intro z
    apply t
    rw [z]
    simp [triple,crossR,inner]
  refine ⟨e,f,g,?_⟩
  have l1 := scale_lower (direction_unit e) ea eb
  have l2 := scale_lower (direction_unit f) ea ec
  have l3 := scale_lower (direction_unit g) eb ed
  unfold direction
  rw [triple_scale,target_determinant,abs_mul,abs_mul,abs_mul,abs_mul,
    show 6*m+6*p = (2*m+2*m+2*m)+(3*p+3*p) by omega,
    step_split,step_split (2*m+2*m) (2*m),step_split (2*m) (2*m),step_split (3*p) (3*p)]
  have mul {x y z w : ℝ} (a : x ≤ |y|) (b : z ≤ |w|) (c : 0 ≤ z) :
      x*z ≤ |y| * |w| := mul_le_mul a b c (abs_nonneg _)
  have v := mul_le_mul (mul l1 l2 (step_pos _).le) l3 (step_pos _).le (by positivity)
  exact mul_le_mul v (mul h k (step_pos _).le) (mul_nonneg (step_pos _).le (step_pos _).le)
    (by positivity)

theorem axis_pencil {k d m K : ℕ} {p q n A B X : V}
    (hs : Seed p q n)
    (ne : crossR (lift A-lift X) (lift B-lift X) ≠ 0)
    (hp : err (lift p) (lift A) ≤ step (edgeBits k d m)^2)
    (hq : err (lift q) (lift B) ≤ step (edgeBits k d m)^2)
    (sep : step d^2 ≤ len (lift B-lift A)) (span : len (lift X-lift A) ≤ (2:ℝ)^(2*m))
    (h : k+m+5 ≤ K) :
    let u := direction (crossR (lift A-lift X) (lift B-lift X))
    let z := axis A B X K
    err (lift (pencil n p q z).1) u ≤ step k^2 ∧
    (residual (pencil n p q z) (lift X))^2 ≤ step k^2 := by
  intro u z
  have hv : inner (lift A-lift X) u = 0 ∧ inner (lift B-lift X) u = 0 :=
    perpendicular _ _ _
  have orth : inner (lift B-lift A) u = 0 := by
    simp [inner] at hv ⊢
    linarith only [hv.1,hv.2]
  have e := (axis_error K ne).trans
    (mul_le_mul_of_nonneg_left (step2_down h) (by norm_num : (0:ℝ) ≤ 3))
  have t := approximate_normal (k:=k+m+1) (d:=d) hs (direction_unit ne) orth hp hq sep e
  exact ⟨t.trans (step2_down (by omega)),anchor_residual (seed_plane hs z).1 hv.1 span
    (hp.trans (step2_down (show k+m+1 ≤ edgeBits k d m by unfold edgeBits; omega))) t⟩

variable {α : Type} {e B p k K : ℕ} {f : α → R} {g : α → V} {a b c d x y : α}

theorem propose_point {A B' C D ab ac bd : V}
    (r : Robust e B p f g) (h : Four.distinct (x,a,b,c)) (j : Four.distinct (x,a,b,d))
    (pa : err (lift A) (lift (g a)) ≤ step (need k (marginBits B p) (B+3))^2)
    (pb : err (lift B') (lift (g b)) ≤ step (need k (marginBits B p) (B+3))^2)
    (pc : err (lift C) (lift (g c)) ≤ step (need k (marginBits B p) (B+3))^2)
    (pd : err (lift D) (lift (g d)) ≤ step (need k (marginBits B p) (B+3))^2)
    (h₁ : Seed A B' ab) (h₂ : Seed A C ac) (h₃ : Seed B' D bd)
    (n : requestBits k (marginBits B p) (B+3) ≤ K) :
    let t := threePlanes A B' C D ab ac bd (axis (g a) (g b) (g x) K)
      (axis (g a) (g c) (g x) K) (axis (g b) (g d) (g x) K)
    t.good ∧ err (lift t.point) (lift (g x)) ≤ step k^2 := by
  have size (i : α) : len (lift (g i)-lift (g x)) ≤ (2:ℝ)^(2*(B+3)) :=
    span_points (length_bound (r.size i)) (length_bound (r.size x))
  obtain ⟨ab',ac',bd',sep⟩ := direction_bound (size a) (size b) (size c) (size d)
    (r.clear.triple_bound h) (r.clear.triple_bound j)
  have u := r.geometry h j
  have z₁ := axis_pencil (k:=k+marginBits B p+3) h₁ ab' pa pb u.ab u.ax n
  have z₂ := axis_pencil (k:=k+marginBits B p+3) h₂ ac' pa pc u.ac u.ax n
  have z₃ := axis_pencil (k:=k+marginBits B p+3) h₃ bd' pb pd u.bd u.bx n
  exact meet_close (k:=k) (d:=marginBits B p)
    (a:=pencil ab A B' (axis (g a) (g b) (g x) K))
    (b:=pencil ac A C (axis (g a) (g c) (g x) K))
    (c:=pencil bd B' D (axis (g b) (g d) (g x) K))
    (seed_plane h₁ _).1 (seed_plane h₂ _).1 (seed_plane h₃ _).1
    (direction_unit ac') (direction_unit bd') sep z₁.1 z₂.1 z₃.1 z₁.2 z₂.2 z₃.2

theorem propose_pair {s : Boundary}
    (r : Robust e B p f g) (h : Four.distinct (x,a,b,c)) (j : Four.distinct (x,a,b,d))
    (l : Four.distinct (y,c,d,x))
    (t : Acc (k+cost (marginBits B p) (B+3)) s (Tagged.quad (lift ∘ g) a b c d))
    (n : k+cost (marginBits B p) (B+3) ≤ K) :
    let z := proposal (g a) (g b) (g c) (g d) (g x) (g y) K
    Certified s z ∧ err (lift (front s z).point) (lift (g x)) ≤ step k^2 ∧
      err (lift (back s z).point) (lift (g y)) ≤ step k^2 ∧
      Acc k (childA s z) (Tagged.quad (lift ∘ g) a x c y) ∧
      Acc k (childB s z) (Tagged.quad (lift ∘ g) b x d y) := by
  let D := marginBits B p
  let m := B+3
  have a₁ := t.lower (k:=need (need k D m) D m) (by unfold need edgeBits cost D m; omega)
  have a₂ := t.lower (k:=need k D m) (by unfold need edgeBits cost D m; omega)
  have a₃ := t.lower (k:=k) (by omega)
  obtain ⟨i,u,w,v,valid⟩ := a₁
  have h₁ : requestBits (need k D m) D m ≤ K := by
    unfold requestBits need edgeBits D m
    unfold cost at n
    omega
  have h₂ : requestBits k D m ≤ K := by
    unfold requestBits D m
    unfold cost at n
    omega
  obtain ⟨ok,pt⟩ := propose_point (k:=need k D m) r h j i u w v valid.front valid.left valid.right h₁
  let F := threePlanes s.a s.b s.c s.d s.ab s.ac s.bd
    (axis (g a) (g b) (g x) K) (axis (g a) (g c) (g x) K) (axis (g b) (g d) (g x) K)
  have ca : Seed s.c F.point F.left.1 :=
    (join (x:=axis (g a) (g c) (g x) K) valid.left (Triple.hits ok).2.1).last
  have db : Seed s.d F.point F.right.1 :=
    (join (x:=axis (g b) (g d) (g x) K) valid.right (Triple.hits ok).2.2).last
  obtain ⟨good,pb⟩ := propose_point (k:=k) r l l a₂.2.2.1 a₂.2.2.2.1 pt pt valid.back ca db h₂
  intro z
  have cert : Certified s z := advance s z valid ok good
  have pf := pt.trans (step2_down (show k ≤ need k D m by unfold need edgeBits; omega))
  exact ⟨cert,pf,pb,⟨a₃.1,pf,a₃.2.2.1,pb,cert.nextA⟩,
    ⟨a₃.2.1,pf,a₃.2.2.2.1,pb,cert.nextB⟩⟩

#print axioms propose_pair
end SaddleMount.TrianglePair.Approx.Quant
end
