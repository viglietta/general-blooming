import DividerMotionRelabel

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion Set
open scoped Classical
variable {q : ℕ} {B : Type} {μ t u : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)
  {d e : X.layout.Face} {P Q : Point}

def draw (d : X.layout.Face) (P : Point) : ℝ × ℝ :=
  ((X.dock.frame (X.net d P)).1,(X.dock.frame (X.net d P)).2.2)

theorem flat (h1 : T.Safe 1) (hp : P ∈ X.polygon d) :
    (X.dock.frame (X.net d P)).2.1 = 0 := by
  obtain ⟨x,hx,rfl⟩ := (X.unpack d).2.mem.mp hp
  unfold net
  rw [Plate.Face.eval_at hx]
  exact X.dock.flat h1 _

theorem net_rigid (hp : P ∈ X.polygon d) (hq : Q ∈ X.polygon d) :
    sqDist (X.net d P) (X.net d Q) = sqDist P Q := by
  obtain ⟨x,hx,rfl⟩ := (X.unpack d).2.mem.mp hp
  obtain ⟨y,hy,rfl⟩ := (X.unpack d).2.mem.mp hq
  unfold net
  rw [Plate.Face.eval_at hx,Plate.Face.eval_at hy]
  exact X.dock.release_rigid hx hy 2

theorem planar_rigid (h1 : T.Safe 1) (hp : P ∈ X.polygon d) (hq : Q ∈ X.polygon d) :
    dist2 (X.draw d P) (X.draw d Q) = sqDist P Q := by
  have e := X.net_rigid hp hq
  rw [← X.dock.rigid] at e
  simp only [sqDist,X.flat h1 hp,X.flat h1 hq,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at e
  exact e

theorem planar_exact (h0 : T.Safe 0) (h1 : T.Safe 1)
    (hp : P ∈ X.polygon d) (hq : Q ∈ X.polygon e) :
    X.draw d P = X.draw e Q ↔ P = Q ∧ X.labels.linked P d e := by
  rw [← X.net_exact h0 h1 hp hq]
  constructor
  · intro h
    exact X.dock.frame.injective (Prod.ext (Prod.mk.inj h).1
      (Prod.ext ((X.flat h1 hp).trans (X.flat h1 hq).symm) (Prod.mk.inj h).2))
  · intro h
    simp only [draw,h]

theorem planar_segment (h1' : T.Safe 1) (hp : P ∈ X.polygon d) (hq : Q ∈ X.polygon d)
    {s : ℝ} (hs : s ∈ UnitRange) :
    X.draw d (mix3 P Q s) = (1-s) • X.draw d P + s • X.draw d Q := by
  have hz := mix_in ((X.unpack d).2.convex) hp hq hs
  have h1 := X.planar_rigid h1' hz hp
  have h2 := X.planar_rigid h1' hz hq
  have h3 := X.planar_rigid h1' hp hq
  have h0 : dist2 (X.draw d (mix3 P Q s)) ((1-s) • X.draw d P+s • X.draw d Q) = 0 := by
    let R := X.draw d (mix3 P Q s)
    let Y := X.draw d Q
    let X := X.draw d P
    change dist2 R ((1-s) • X + s • Y) = 0
    change dist2 R X = _ at h1
    change dist2 R Y = _ at h2
    change dist2 X Y = _ at h3
    simp only [dist2,sqDist,mix3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] at h1 h2 h3 ⊢
    linear_combination (1-s)*h1+s*h2-s*(1-s)*h3
  generalize X.draw d (mix3 P Q s) = U, (1-s) • X.draw d P+s • X.draw d Q = V at h0 ⊢
  unfold dist2 at h0
  exact Prod.ext (by nlinarith [sq_nonneg (U.2-V.2)]) (by nlinarith [sq_nonneg (U.1-V.1)])

theorem planar_convex (h1' : T.Safe 1) (d : X.layout.Face) : Convex ℝ (X.draw d '' X.polygon d) := by
  rintro _ ⟨P,hp,rfl⟩ _ ⟨Q,hq,rfl⟩ a b ha hb h
  have hs : b ∈ UnitRange := ⟨hb,by linarith⟩
  refine ⟨_,mix_in ((X.unpack d).2.convex) hp hq hs,?_⟩
  rw [X.planar_segment h1' hp hq hs,show 1-b = a by linarith]

structure StrictDrawing : Prop where
  tree : X.layout.IsTree
  rigid : ∀ d, ∀ P ∈ X.polygon d, ∀ Q ∈ X.polygon d,
    dist2 (X.draw d P) (X.draw d Q) = sqDist P Q
  convex : ∀ d, Convex ℝ (X.draw d '' X.polygon d)
  exact_contacts : ∀ d e, ∀ P ∈ X.polygon d, ∀ Q ∈ X.polygon e,
    X.draw d P = X.draw e Q ↔ P = Q ∧ X.labels.linked P d e

theorem strict (h0 : T.Safe 0) (h1 : T.Safe 1) : X.StrictDrawing where
  tree := X.layout.tree
  rigid _ _ hp _ hq := X.planar_rigid h1 hp hq
  convex := X.planar_convex h1
  exact_contacts _ _ _ hp _ hq := X.planar_exact h0 h1 hp hq

theorem cont (h1 : T.Safe 1) (hp : P ∈ X.polygon d) : Continuous (X.move d P) := by
  obtain ⟨x,hx,rfl⟩ := (X.unpack d).2.mem.mp hp
  unfold move
  rw [Plate.Face.eval_at hx]
  exact X.dock.continuous h1 x

theorem at_start (hp : P ∈ X.polygon d) : X.move d P 0 = P := by
  obtain ⟨x,hx,rfl⟩ := (X.unpack d).2.mem.mp hp
  unfold move
  rw [Plate.Face.eval_at hx,X.dock.bloom_start,x.start]

theorem at_finish (hp : P ∈ X.polygon d) : X.move d P 4 = X.net d P := by
  obtain ⟨x,hx,rfl⟩ := (X.unpack d).2.mem.mp hp
  unfold move net
  rw [Plate.Face.eval_at hx,Plate.Face.eval_at hx,X.dock.bloom_finish]

theorem moving_rigid (hp : P ∈ X.polygon d) (hq : Q ∈ X.polygon d)
    (hu : u ∈ Icc (0:ℝ) 4) : sqDist (X.move d P u) (X.move d Q u) = sqDist P Q := by
  obtain ⟨x,hx,rfl⟩ := (X.unpack d).2.mem.mp hp
  obtain ⟨y,hy,rfl⟩ := (X.unpack d).2.mem.mp hq
  unfold move
  rw [Plate.Face.eval_at hx,Plate.Face.eval_at hy,X.dock.bloom_rigid hx hy hu,
    X.dock.bloom_start,X.dock.bloom_start,x.start,y.start]

theorem moving_exact (h : ∀ v ∈ UnitRange, T.Safe v)
    (hp : P ∈ X.polygon d) (hq : Q ∈ X.polygon e) (hu : u ∈ Ioc (0:ℝ) 4) :
    X.move d P u = X.move e Q u ↔ P = Q ∧ X.labels.linked P d e := by
  rw [← X.net_exact (h 0 ⟨le_rfl,zero_le_one⟩) (h 1 ⟨zero_le_one,le_rfl⟩) hp hq]
  obtain ⟨x,hx,rfl⟩ := (X.unpack d).2.mem.mp hp
  obtain ⟨y,hy,rfl⟩ := (X.unpack e).2.mem.mp hq
  unfold move net
  rw [Plate.Face.eval_at hx,Plate.Face.eval_at hy,Plate.Face.eval_at hx,Plate.Face.eval_at hy]
  exact X.dock.bloom_contact h _ _ hu

structure ExactBloom : Prop where
  continuous : ∀ d, ∀ P ∈ X.polygon d, Continuous (X.move d P)
  start : ∀ d, ∀ P ∈ X.polygon d, X.move d P 0 = P
  finish : ∀ d, ∀ P ∈ X.polygon d, X.move d P 4 = X.net d P
  rigid : ∀ d, ∀ P ∈ X.polygon d, ∀ Q ∈ X.polygon d, ∀ v ∈ Icc (0:ℝ) 4,
    sqDist (X.move d P v) (X.move d Q v) = sqDist P Q
  exact_contacts : ∀ d e, ∀ P ∈ X.polygon d, ∀ Q ∈ X.polygon e, ∀ v ∈ Ioc (0:ℝ) 4,
    X.move d P v = X.move e Q v ↔ P = Q ∧ X.labels.linked P d e

theorem bloom (h : ∀ v ∈ UnitRange, T.Safe v) : X.ExactBloom where
  continuous _ _ hp := X.cont (h _ ⟨zero_le_one,le_rfl⟩) hp
  start _ _ hp := X.at_start hp
  finish _ _ hp := X.at_finish hp
  rigid _ _ hp _ hq _ hu := X.moving_rigid hp hq hu
  exact_contacts _ _ _ hp _ hq _ hu := X.moving_exact h hp hq hu

#print axioms strict
#print axioms bloom
end FreeNet.Distributed.DividerTree.Slabs.Actual
