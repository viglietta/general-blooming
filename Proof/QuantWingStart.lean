import WingChain
import QuantEncoding

namespace SaddleMount.TrianglePair.Wing
open ExplicitNormal EffectivePlane Approx Approx.Quant Approx.Grid TriangleTree.Deform

variable {α : Type} {e B p k K : ℕ} {f : α → R} {g : α → V} {a b c d x : α}

def headPlanes (a b c d x : V) (K : ℕ) (P Q n D : V) : Triple :=
  ⟨pencil n P Q (axis a b x K),firstPlane a c x P K,firstPlane b d x D K⟩

theorem head_close (r : Robust e B p f g)
    (h : Four.distinct (x,a,b,c)) (j : Four.distinct (x,a,b,d))
    {P Q n D : V} (hs : Seed P Q n)
    (hp : err (lift P) (lift (g a)) ≤ EffectivePlane.step (need k (marginBits B p) (B+3))^2)
    (hq : err (lift Q) (lift (g b)) ≤ EffectivePlane.step (need k (marginBits B p) (B+3))^2)
    (hd : err (lift D) (lift (g d)) ≤ EffectivePlane.step (need k (marginBits B p) (B+3))^2)
    (m : requestBits k (marginBits B p) (B+3) ≤ K) :
    let t := headPlanes (g a) (g b) (g c) (g d) (g x) K P Q n D
    t.good ∧ err (lift t.point) (lift (g x)) ≤ EffectivePlane.step k^2 ∧ Face P Q t.point t.base.1 ∧
      Seed t.point P (unit (g x) (g a) (g c) K) ∧ Seed D t.point (unit (g b) (g d) (g x) K) := by
  let J := k+marginBits B p+3
  let M := B+3
  have size (i j : α) : len (lift (g i)-lift (g j)) ≤ (2:ℝ)^(2*M) :=
    span_points (length_bound (r.size i)) (length_bound (r.size j))
  obtain ⟨ab,ac,bd,sep⟩ := direction_bound (size a x) (size b x) (size c x) (size d x)
    (r.clear.triple_bound h) (r.clear.triple_bound j)
  have u := r.geometry h j
  have em : J+M+5 ≤ K := m
  have e₁ := axis_pencil (k:=J) hs ab hp hq u.ab u.ax em
  have e₂ := unit_error ac em
  have e₃ := unit_error bd em
  have small := step2_down (show J+M+1 ≤ need k (marginBits B p) M by
    unfold need edgeBits J; omega)
  have v := anchor_residual (free_unit _) (perpendicular _ _ _).1 (size x a) (hp.trans small) e₂
  have w := anchor_residual (free_unit _) (perpendicular _ _ _).2 (size x d) (hd.trans small) e₃
  have high := step2_down (show J ≤ J+M+1 by omega)
  intro t
  obtain ⟨nz,close⟩ := meet_close (k:=k) (d:=marginBits B p)
    (a:=t.base) (b:=t.left) (c:=t.right)
    (seed_plane hs _).1 (free_unit _) (free_unit _) (direction_unit ac) (direction_unit bd)
    sep e₁.1 (e₂.trans high) (e₃.trans high) e₁.2 v w
  have eq := Triple.hits (t:=t) nz
  rw [← cycle (g a) (g c) (g x) K]
  exact ⟨nz,close,join (x:=axis (g a) (g b) (g x) K) hs eq.1,
    ⟨free_unit _,eq.2.1⟩,⟨free_unit _,eq.2.2.symm⟩⟩

variable {w : Window α} {s : Boundary}

def Window.headFront (w : Window α) (g : α → V) (K : ℕ) (s : Boundary) :=
  headPlanes (g w.a) (g w.b) (g w.c) (g w.c) (g w.x) K s.a s.b s.ab (g w.c)

def Window.headRear (w : Window α) (g : α → V) (K : ℕ) (s : Boundary) :=
  headPlanes (g w.d) (g w.f) (g w.l) (g w.x) (g w.y) K s.c s.d s.cd (w.headFront g K s).point

def Window.launch (w : Window α) (g : α → V) (K : ℕ) (s : Boundary) : Boundary :=
  let l := w.headFront g K s
  let r := w.headRear g K s
  ⟨l.point,s.a,r.point,s.c,unit (g w.x) (g w.a) (g w.c) K,
    r.right.1,s.ac,unit (g w.y) (g w.d) (g w.l) K⟩

def Window.headBranch (w : Window α) (g : α → V) (K : ℕ) (s : Boundary) : Boundary :=
  let l := w.headFront g K s
  let r := w.headRear g K s
  ⟨s.b,l.point,s.d,r.point,l.base.1,s.bd,r.right.1,r.base.1⟩

structure Initialized (w : Window α) (g : α → V) (K k : ℕ) (s : Boundary) : Prop where
  front : Face s.a s.b (w.launch g K s).a (w.headFront g K s).base.1
  rear : Face s.c s.d (w.launch g K s).c (w.headRear g K s).base.1
  off : Acc k (w.headBranch g K s) (Tagged.quad (lift ∘ g) w.b w.x w.f w.y)
  along : Acc k (w.launch g K s) (Tagged.quad (lift ∘ g) w.x w.a w.y w.d)

def setup (B p : ℕ) := cost (marginBits B p) (B+3)

theorem initialize_window (z : Robust e B p f g) (h : w.Proper)
    (a : Acc (k+setup B p) s (w.starting g)) (n : k+setup B p ≤ K) :
    Initialized w g K k s := by
  let D := marginBits B p
  let M := B+3
  have a₁ := a.lower (k:=need (need k D M) D M) (by unfold need edgeBits setup cost D M; omega)
  have a₂ := a.lower (k:=need k D M) (by unfold need edgeBits setup cost D M; omega)
  have a₃ := a.lower (k:=k) (by omega)
  have h₁ : requestBits (need k D M) D M ≤ K := by
    unfold requestBits need edgeBits D M
    unfold setup cost at n
    omega
  have h₂ : requestBits k D M ≤ K := by
    unfold requestBits D M
    unfold setup cost at n
    omega
  have e₀ : err (lift (g w.c)) (lift (g w.c)) ≤ EffectivePlane.step (need (need k D M) D M)^2 := by
    simp [err,len,inner]; positivity
  have val := a₃.2.2.2.2
  obtain ⟨_,xf,lf,vf,_⟩ := head_close (k:=need k D M) z h.1 h.1 val.front a₁.1 a₁.2.1 e₀ h₁
  obtain ⟨_,yr,lr,vr,tie⟩ := head_close (k:=k) z h.2.1 h.2.2 val.back a₂.2.2.1 a₂.2.2.2.1 xf h₂
  have x := xf.trans (step2_down (show k ≤ need k D M by unfold need edgeBits; omega))
  exact ⟨lf,lr,⟨a₃.2.1,x,a₃.2.2.2.1,yr,⟨lf.last,val.right,tie,lr.last⟩⟩,
    ⟨x,a₃.1,yr,a₃.2.2.1,⟨vf,tie,val.left,vr⟩⟩⟩

theorem Initialized.reduce {m : ℕ} (h : Initialized w g K m s) (v : k ≤ m) :
    Initialized w g K k s := ⟨h.front,h.rear,h.off.lower v,h.along.lower v⟩

theorem Initialized.seed {v : Window α} (h : Initialized w g K k s) (e : w.leads v) :
    Acc k (w.launch g K s) (v.starting g) ∧ v.edge g (w.launch g K s) K := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := e
  unfold Window.edge Window.starting
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  exact ⟨h.along,h.along.2.2.2.2.front,h.along.2.2.2.2.back⟩

def launchBits (k B p n : ℕ) := k+n*rate B p+setup B p

theorem initialize_all (z : Robust e B p f g) {ws : List (Window α)} (j : Indexed (w::ws))
    (a : Acc (launchBits k B p ws.length) s (w.starting g))
    (n : launchBits k B p ws.length ≤ K) :
    Initialized w g K k s ∧ Finished g K k (w.launch g K s) ws := by
  obtain ⟨h,seam,ok⟩ := j
  have start := initialize_window (k:=k+ws.length*rate B p) z h a n
  refine ⟨start.reduce (by omega),advance_all z ws ok (by unfold launchBits at n; omega) ?_⟩
  intro v ts eq
  exact start.seed (seam v ts eq)

#print axioms initialize_all
end SaddleMount.TrianglePair.Wing
