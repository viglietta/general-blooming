import StripTopologyShifts

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open SaddleShell Real

namespace Seam
open EndShift
variable {L M : SaddleShell.Side} {D S x y : ℝ}

theorem coordinate (e : L.det M ≠ 0) (h : n L x y = -D) (k : n M x y = S) :
    along L M x y = EndShift.run L M D S := by
  have q : (-L.b*x + L.a*y) * L.det M = S + D * scalar L M := by
    unfold n at h k
    unfold scalar Side.det
    linear_combination (M.a*x+M.b*y)*L.unit - (L.a*M.a+L.b*M.b)*h + k
  rw [along,show |L.det M| / L.det M = L.det M / |L.det M| by
    rw [div_eq_div_iff e (abs_ne_zero.mpr e)]
    simpa only [pow_two] using sq_abs (L.det M),←mul_div_assoc,q]
  rfl

def flat (p : SaddlePolygon.Point) : Point := (p.1,p.2,0)
def place (r : SaddlePolygon.Point) (t : ℝ) : Point := (r.1,r.2,t)

theorem lengths {p q r : SaddlePolygon.Point} (e : L.det M ≠ 0)
    (hp : L.slack p.1 p.2 0 = 0) (hq : L.slack q.1 q.2 0 = 0)
    (hm : M.slack p.1 p.2 0 = 0) (hv : 0 < M.slack q.1 q.2 0)
    (r₁ : L.slack r.1 r.2 0 = D) (r₂ : M.slack r.1 r.2 0 = -S) (t : ℝ) :
    let l := √(sqDist (flat p) (flat q))
    0 < l ∧
      sqDist (place r t) (flat q) - sqDist (place r t) (flat p) - sqDist (flat p) (flat q) =
      2 * EndShift.run L M D S * l := by
  intro l
  let a := p.1-q.1
  let b := p.2-q.2
  let u := r.1-p.1
  let v := r.2-p.2
  unfold SaddleShell.Side.slack at hp hq hm hv r₁ r₂
  have h1 : n L a b = 0 := by unfold n a b; linarith only [hp,hq]
  have h2 : 0 < n M a b := by unfold n a b; linarith only [hm,hv]
  have h3 : n L u v = -D := by unfold n u v; linarith only [hp,r₁]
  have h4 : n M u v = S := by unfold n u v; linarith only [hm,r₂]
  have g := along_pos e h1 h2
  have f := coordinate e h3 h4
  have z : l = along L M a b := by
    have d : sqDist (flat p) (flat q) = a^2+b^2 := by simp [sqDist,flat,a,b]
    unfold l
    rw [d,pythagoras e,h1,zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_sq g.le]
  have t1 := pythagoras e (a+u) (b+v)
  rw [show n L (a+u) (b+v) = n L u v by unfold n at *; linarith only [h1],
    show along L M (a+u) (b+v) = along L M a b + along L M u v by unfold along; ring] at t1
  have t2 := pythagoras e u v
  have t3 := pythagoras e a b
  rw [h1] at t3
  rw [z,←f]
  refine ⟨g,?_⟩
  simp only [sqDist,place,flat,sub_zero]
  unfold a b u v at *
  linarith only [t1,t2,t3]

def endpoint (P : Original) (e : P.Edge) (b : Bool) :=
  (P.polygon.labels P.start (if b then e+1 else e)).val

theorem strict (P : Original) (e : P.Edge) (b : Bool) :
    let p := endpoint P e b
    let q := endpoint P e (!b)
    let L := P.side e
    let M := P.side (P.angle e b)
    L.slack p.1 p.2 0 = 0 ∧ L.slack q.1 q.2 0 = 0 ∧ M.slack p.1 p.2 0 = 0 ∧
      0 < M.slack q.1 q.2 0 := by
  obtain ⟨μ,u,h⟩ := P.polygon.tolerance
  let c := P.polygon.namedCorners P.start (h μ ⟨u,le_rfl⟩) 0
  have r : endpoint P e true = ((c.r e).x,(c.r e).y) := by
    rw [endpoint,ite_eq_left rfl,P.polygon.labels_next]
    rfl
  have l : endpoint P e false = ((c.l e).x,(c.l e).y) := rfl
  intro p q L M
  unfold p q
  cases b
  · rw [Bool.not_false,l,r]
    exact ⟨(c.l e).first,(c.r e).first,(c.l e).second,
      u.trans_le ((c.r e).margin _ (c.l e).different (c.distinct e).symm)⟩
  rw [Bool.not_true,l,r]
  exact ⟨(c.r e).first,(c.l e).first,(c.r e).second,
    u.trans_le ((c.l e).margin _ (c.r e).different (c.distinct e))⟩

def OnRear (P : Original) (e : P.Edge) (b : Bool) (t D S : ℝ) (R : Point) :=
  ∃ r : SaddlePolygon.Point, P.frame.f (place r t) = R ∧
    (P.side e).slack r.1 r.2 0 = D ∧ (P.side (P.angle e b)).slack r.1 r.2 0 = -S

theorem measured {P : Original} {e : P.Edge} {b : Bool} {t : ℝ} {R : Point}
    (s : OnRear P e b t D S R) :
    let p := P.corner e b
    let q := P.corner e (!b)
    let l := √(sqDist p q)
    0 < l ∧ sqDist R q - sqDist R p - sqDist p q =
      2 * EndShift.run (P.side e) (P.side (P.angle e b)) D S * l := by
  obtain ⟨r,rfl,f,g⟩ := s
  obtain ⟨a,c,d,h⟩ := strict P e b
  simp only [Original.corner,P.frame.rigid]
  exact lengths (p:=endpoint P e b) (q:=endpoint P e (!b)) (r:=r)
    (P.angle_ne e b) a c d h f g t

theorem transferred {A B : Original} {K : Joint} (F : A.Pair B K) (b : Bool)
    {s z t : ℝ} {R : Point}
    (p : OnRear A F.i b t D s R)
    (q : OnRear B F.j (F.ends b) t D z R) : z = (F.transmit b).send D s := by
  obtain ⟨a,h⟩ := measured p
  obtain ⟨_,g⟩ := measured q
  have n : F.ends (!b) = !(F.ends b) := by
    have u : F.ends (!b) ≠ F.ends b := F.ends.injective.ne (by cases b <;> decide)
    cases x : F.ends b <;> cases y : F.ends (!b) <;> simp [x,y] at *
  rw [F.matching b,F.matching (!b),n] at a h
  have r := mul_right_cancel₀ a.ne' (g.symm.trans h)
  have y := mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num) r
  change z = adjust (B.side F.j) (B.side (B.angle F.j (F.ends b))) D
    (EndShift.run (A.side F.i) (A.side (A.angle F.i b)) D s)
  rw [←y]
  exact (EndShift.solve (B.angle_ne _ _)).symm

structure Welded {ι : Type} (R : Blueprint ι) (ω τ : ℝ) where
  shift : ∀ i, (R.panel i).Edge → ℝ
  bounds : ∀ i e, R.hinge i e = none → ω/2 < shift i e ∧ shift i e < 3*ω/2
  starts : ∀ i e, R.hinge i e = none →
    (∀ j, ∀ h : R.edge j i, ∀ b, (R.pair j i h).far b ≠ e) → shift i e = ω
  seam : ∀ i j, ∀ h : R.edge i j, ∀ b,
    let F := R.pair i j h
    let d := inset (R.joint j).start τ τ
    ∃ x, OnRear (R.panel i) F.i b τ d (shift i (F.near b)) x ∧
      OnRear (R.panel j) F.j (F.ends b) τ d (shift j (F.far b)) x

def Welded.shifts {ι : Type} {R : Blueprint ι} {ω τ : ℝ} (w : Welded R ω τ) :
    Shifts R ω τ where
  value := w.shift
  range := w.bounds
  fresh := w.starts
  pass i j h b := by
    obtain ⟨_,p,q⟩ := w.seam i j h b
    exact transferred (R.pair i j h) b p q

#print axioms Welded.shifts
#print axioms transferred
end Seam
end PairedInteger.Strip.Topology
end
