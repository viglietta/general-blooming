import StripPositiveNormals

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
variable {p q : V} {h k δ φ ψ : ℝ} {F G : Frame}

theorem small_residual {p u o : V} (a : sep p u ≤ δ) (b : |h-dot u o| ≤ δ)
    (m : len o ≤ M) : |h-dot p o| ≤ (1+M)*δ := by
  rw [show h-dot p o = (h-dot u o) - dot (sub p u) o by simp only [dot,sub];ring]
  refine (abs_sub _ _).trans ((add_le_add b ((dot_le _ _).trans
    (mul_le_mul a m (nonneg _) ((sep_nonneg _ _).trans a)))).trans_eq ?_)
  ring

theorem compensate (u : sq p = 1) (v : sq q = 1)
    (c : |dot p q| ≤ 19/100) (a : |h| ≤ ε) (b : |k| ≤ ε) :
    ∃ w, dot p w = h ∧ dot q w = k ∧ len w ≤ 8*ε := by
  let d := dot p q
  let y := 1 - d^2
  have s : (1:ℝ)/2 ≤ y := by
    have f := pow_le_pow_left₀ (abs_nonneg _) c 2
    rw [sq_abs] at f
    unfold y d
    linarith only [f]
  have t : 0 < y := by linarith only [s]
  let e := (h-d*k)/y
  let f := (k-d*h)/y
  have g : 0 ≤ ε := (abs_nonneg _).trans a
  have r {h k : ℝ} (a : |h| ≤ ε) (b : |k| ≤ ε) : |(h-d*k)/y| ≤ 4*ε := by
    have c' : |d| ≤ 1 := by exact c.trans (by norm_num)
    rw [abs_div,abs_of_pos t,div_le_iff₀ t]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have l := mul_le_mul c' b (abs_nonneg _) (by norm_num)
    linarith only [a,l,mul_le_mul_of_nonneg_right s g]
  refine ⟨add (sm e p) (sm f q),?_,?_,?_⟩
  · rw [show dot p (add (sm e p) (sm f q)) = e*sq p + f*d by
      simp only [d,add,sm,SaddleKin.sq,dot];ring,u]
    unfold e f
    field_simp
    unfold y
    ring
  · rw [show dot q (add (sm e p) (sm f q)) = f*sq q + e*d by
      simp only [d,add,sm,SaddleKin.sq,dot];ring,v]
    unfold e f
    field_simp
    unfold y
    ring
  apply (add_le _ _).trans
  rw [sm_len,sm_len,unit_len u,unit_len v,mul_one,mul_one]
  exact (add_le_add (r a b) (r b a)).trans_eq (by ring)

theorem fix_origin (u : sq p = 1) (v : sq q = 1) (c : |dot p q| ≤ 19/100)
    {o : V} (a : |h-dot p o| ≤ ε) (b : |k-dot q o| ≤ ε) :
    ∃ x, dot p x = h ∧ dot q x = k ∧ sep x o ≤ 8*ε := by
  obtain ⟨w,e,f,g⟩ := compensate u v c a b
  refine ⟨add w o,?_,?_,?_⟩
  · rw [show dot p (add w o) = dot p w + dot p o by simp only [add,dot];ring,e,sub_add_cancel]
  · rw [show dot q (add w o) = dot q w + dot q o by simp only [add,dot];ring,f,sub_add_cancel]
  rw [sep,show sub (add w o) o = w by ext <;> simp [add,sub]]
  exact g

theorem axis_error (a : sep (baseN G) (baseN F) ≤ δ)
    (b : sep (bladeN G ψ) (bladeN F φ) ≤ δ)
    (u : ψ ∈ Set.Icc (4*π/9) (5*π/9)) (t : |ψ-φ| ≤ 16*δ) :
    sep G.z F.z ≤ 36*δ := by
  have r := crossed (bladeN G ψ) (bladeN F φ) (baseN G) (baseN F)
  rw [unit_len (bladeN_sq G ψ),unit_len (baseN_sq F),bladeN_cross,bladeN_cross,
    one_mul,mul_one] at r
  have f := scaled (sin φ) (sin ψ) F.z F.z
  rw [sep_self,mul_zero,zero_add,unit_len F.sz,mul_one,abs_sub_comm] at f
  have d := (triangle (sm (sin ψ) G.z) (sm (sin φ) F.z) (sm (sin ψ) F.z)).trans
    (add_le_add (r.trans (add_le_add a b)) (f.trans (trig.1.trans t)))
  have g := (SaddleShell.initial_section u).2.2
  have y : (1:ℝ)/2 ≤ sin ψ := by linarith only [g]
  rw [sep,show sub (sm (sin ψ) G.z) (sm (sin ψ) F.z) = sm (sin ψ) (sub G.z F.z)
    by ext <;> simp only [sm,sub] <;> ring,sm_len,abs_of_nonneg (by linarith only [y])] at d
  unfold sep
  linarith only [d,mul_le_mul_of_nonneg_right y (nonneg (sub G.z F.z))]

structure BladeHinge (F : Frame) (φ : ℝ) (p q : V) (h k δ M : ℝ) where
  G : Frame
  range : aperture p q ∈ Set.Icc (4*π/9) (5*π/9)
  first : baseN G = p
  second : bladeN G (aperture p q) = q
  plane : dot p G.origin = h
  other : dot q G.origin = k
  shift : sep G.origin F.origin ≤ 8*((1+M)*δ)
  offset : |aperture p q-φ| ≤ 16*δ
  heading : sep G.z F.z ≤ 36*δ

theorem build_hinge (u : sq p = 1) (v : sq q = 1)
    (a : sep p (baseN F) ≤ δ) (b : sep q (bladeN F φ) ≤ δ)
    (x : |h-dot (baseN F) F.origin| ≤ δ) (y : |k-dot (bladeN F φ) F.origin| ≤ δ)
    (m : len F.origin ≤ M) (r : φ ∈ Set.Icc (11*π/24) (13*π/24))
    (d : δ ≤ 1/1024) : Nonempty (BladeHinge F φ p q h k δ M) := by
  have l := near_cos u (bladeN_sq F φ) a b
  rw [bladeN_dot,←aperture_cos u v] at l
  obtain ⟨t,e⟩ := tilt_close (x:=aperture p q) ⟨arccos_nonneg _,arccos_le_pi _⟩ r d l
  have j := SaddleShell.initial_section t
  have f : |dot p q| ≤ 19/100 := by
    rw [←abs_neg,←aperture_cos u v]
    exact abs_le.mpr ⟨j.1,j.2.1⟩
  obtain ⟨o,s,w,z⟩ := fix_origin u v f (small_residual a x m) (small_residual b y m)
  obtain ⟨G,rfl,H,Q⟩ := normal_frame u v (by linarith only [j.2.2]) o
  refine ⟨⟨G,t,H,Q,s,w,z,e,axis_error ?_ ?_ t e⟩⟩
  · rw [H];exact a
  rw [Q];exact b

#print axioms build_hinge
end SaddleMount.Strip.Positive
end
