import QuantTree

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane

theorem round_point {X : R} {m : ℕ} (k : ℕ) (h : len X ≤ (2:ℝ)^(2*m)) :
    ∃ p : V, Bound (m+(k+1)) p ∧ err (lift p) X ≤ step k^2 := by
  rw [Nat.mul_comm 2 m,pow_mul] at h
  simp only [len,inner] at h
  have single {a : ℝ} (t : a^2 ≤ ((2:ℝ)^m)^2) : |a| ≤ 2^m :=
    (sq_le_sq.mp t).trans (abs_of_pos (by positivity)).le
  have a : |X.1| ≤ 2^m := single (by linarith only [h,sq_nonneg X.2.1,sq_nonneg X.2.2])
  have b : |X.2.1| ≤ 2^m := single (by linarith only [h,sq_nonneg X.1,sq_nonneg X.2.2])
  have c : |X.2.2| ≤ 2^m := single (by linarith only [h,sq_nonneg X.1,sq_nonneg X.2.1])
  obtain ⟨x,hx,ex⟩ := dyadic (k+1) m a
  obtain ⟨y,hy,ey⟩ := dyadic (k+1) m b
  obtain ⟨z,hz,ez⟩ := dyadic (k+1) m c
  refine ⟨(x,y,z),⟨hx,hy,hz⟩,?_⟩
  simp only [err,len,inner,lift,Prod.fst_sub,Prod.snd_sub]
  rw [step_split k 1,show step 1 = 1/2 by norm_num [step]] at ex ey ez
  linarith only [ex,ey,ez,sq_nonneg (step k)]

theorem span_points {X A : R} {m : ℕ} (h : len X ≤ (2:ℝ)^(2*m))
    (a : len A ≤ (2:ℝ)^(2*m)) : len (X-A) ≤ (2:ℝ)^(2*(m+1)) := by
  have t := triangle X 0 A
  rw [flip 0 A] at t
  simp only [err,sub_zero] at t
  rw [Nat.mul_add,mul_one,pow_add]
  linarith only [t,h,a]

theorem anchor_height {p n : V} {K : ℕ} (hp : Bound K p) (hn : Bound K n) :
    planeBound (6*K+2) (n,dot p n) :=
  ⟨hn.mono (by omega),(hp.inner hn).mono (by omega)⟩

def level (k m : ℕ) := k+3+(m+1)+1
def width (k m : ℕ) := 24*level k m+112
def rootBits (k m : ℕ) := 30*(6*width k m+2)+10

theorem bridge {A D X : R} {k m : ℕ} {a d : V}
    (hA : len A ≤ (2:ℝ)^(2*m)) (hD : len D ≤ (2:ℝ)^(2*m))
    (hX : len X ≤ (2:ℝ)^(2*m))
    (ba : Bound (width k m) a) (bd : Bound (width k m) d)
    (ea : err (lift a) A ≤ step (level k m)^2)
    (ed : err (lift d) D ≤ step (level k m)^2) :
    ∃ x n r : V, Seed a x n ∧ Seed x d r ∧ err (lift x) X ≤ step k^2 ∧
      Bound (rootBits k m) x ∧ Bound (rootBits k m) n ∧ Bound (rootBits k m) r := by
  obtain ⟨u,hu,ua⟩ := Initial.perpendicular_one (A-X)
  obtain ⟨v,hv,uv,vd⟩ := Initial.perpendicular_two u (D-X) hu
  let w := crossR u v
  have hw : len w = 1 := by
    change inner (crossR u v) (crossR u v) = 1
    rw [Initial.lagrange,hu,uv,show inner v v = 1 from hv]
    norm_num
  have sep : step 0 ≤ |triple u v w| := by
    have eq : triple u v w = len w := by
      simp only [w,triple,len,inner,crossR]
      ring
    rw [eq,hw]
    norm_num [step]
  obtain ⟨n,_,hn,en,_,bn,_⟩ := free_plane (a:=0) (B:=0) hu (by norm_num) (level k m)
  obtain ⟨r,_,hr,er,_,br,_⟩ := free_plane (a:=0) (B:=0) hv (by norm_num) (level k m)
  obtain ⟨s,_,hs,es,_,bs,_⟩ := free_plane (a:=0) (B:=0) hw (by norm_num) (level k m)
  obtain ⟨p,bp,ep⟩ := round_point (level k m) hX
  have e₁ := anchor_residual (k:=k+3) hn ua (span_points hX hA) ea en
  have e₂ := anchor_residual (k:=k+3) hr vd (span_points hX hD) ed er
  have e₃ := anchor_residual (k:=k+3) (u:=w) hs (by simp [inner]) (span_points hX hX) ep es
  have le := step2_down (show k+0+3 ≤ level k m by unfold level; omega)
  obtain ⟨good,near⟩ := meet_close (k:=k)
    (a:=(n,dot a n)) (b:=(r,dot d r)) (c:=(s,dot p s)) hn hr hs hv hw sep
    (en.trans le) (er.trans le) (es.trans le) e₁ e₂ e₃
  have hits := incidence good
  have pb : Bound (width k m) p := bp.mono (by unfold width level; omega)
  have sz := meet_height (anchor_height ba bn) (anchor_height bd br) (anchor_height pb bs)
  have big : 24*level k m+112 ≤ rootBits k m := by unfold rootBits width; omega
  exact ⟨_,n,r,⟨hn,hits.1.symm⟩,⟨hr,hits.2.1⟩,near,sz,bn.mono big,br.mono big⟩

def Enclosed (m : ℕ) (q : Quad) : Prop :=
  len q.a ≤ (2:ℝ)^(2*m) ∧ len q.b ≤ (2:ℝ)^(2*m) ∧
  len q.c ≤ (2:ℝ)^(2*m) ∧ len q.d ≤ (2:ℝ)^(2*m)

theorem initial {m : ℕ} {q : Quad} (k : ℕ) (h : Enclosed m q) :
    ∃ s : Boundary, s.Small (rootBits k m) ∧ Acc k s q := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  obtain ⟨a,ba,ea⟩ := round_point (level k m) ha
  obtain ⟨d,bd,ed⟩ := round_point (level k m) hd
  have sl : m+(level k m+1) ≤ width k m := by unfold width level; omega
  have sh : width k m ≤ rootBits k m := by unfold rootBits; omega
  obtain ⟨b,p,t,ab,br,eb,bb,bp,bt⟩ := bridge ha hd hb (ba.mono sl) (bd.mono sl) ea ed
  obtain ⟨c,r,u,ac,cr,ec,bc,br',bu⟩ := bridge ha hd hc (ba.mono sl) (bd.mono sl) ea ed
  have le := step2_down (show k ≤ level k m by unfold level; omega)
  exact ⟨⟨a,b,c,d,p,r,t,u⟩,⟨ba.mono (sl.trans sh),bb,bc,bd.mono (sl.trans sh),bp,br',bt,bu⟩,
    ea.trans le,eb,ec,ed.trans le,⟨ab,ac,br,cr⟩⟩

#print axioms initial
end SaddleMount.TrianglePair.Approx.Quant
end
