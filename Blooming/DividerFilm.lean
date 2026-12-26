import DividerSite
noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

open SaddleShell SaddleShell.DividerMotion Scheme
variable {U : Type} [TopologicalSpace U] {Z S} {A : Z.Joints S} {σ : ℝ} {u v : U}

structure Film (A : Z.Joints S) (u v : U) where
  sheet : ∀ i, Trace (A.build.panel i) U
  home : ∀ i p, p ∈ (A.build.panel i).front → (sheet i).f u p = p
  endAt : ∀ i x, x ∈ Z.zone S i →
    (sheet i).f v (site A i x) = Z.spatial S (Front.finish Z S) i x
  along : ∀ i j, Z.link i j → ∀ p, p ∈ (A.build.panel i).front → p ∈ (A.build.panel j).front →
    ∀ t, (sheet j).f t p = (sheet i).f t p

namespace Film
variable (M : Film A u v)
def extAt (i : Tile I) := (M.sheet i).extend (sample _).some u
theorem ext_start (i : Tile I) (p : Point) : (M.extAt i).f u p = p :=
  (M.sheet i).stationary _ u u (fun _ _ => rfl) _
theorem ext_mem (i : Tile I) (t : U) {p : Point} (hp : p ∈ (A.build.panel i).front) :
    (M.extAt i).f t p = (M.sheet i).f t p := by
  have h := (M.sheet i).agrees (sample _).some u t hp
  rwa [M.home i _ hp] at h

def hold (a : Angles I) (i : Tile I) :=
  place (M.extAt i) (frameAt (Z:=Z) (S:=S) a i)

variable (h0 : A.At 0 σ (Front.dial r (Twelve.home I)))
include h0

theorem fixed {i j : Tile I} (e : Z.link i j) :
    sewn (axle Z S j) (M.hold (bent I σ) i) (M.hold (bent I σ) j) := by
  obtain ⟨x,y,n,hx,hy⟩ := ends Z S e
  have f (w) (h : (axle Z S j).line w ∈ Z.weld S j) (t : U) :
      (M.hold (bent I σ) j).f t ((axle Z S j).line w) =
        (M.hold (bent I σ) i).f t ((axle Z S j).line w) := by
    have g := shared A h0 e h
    simp only [hold,place,Homeomorph.trans_apply]
    rw [linked _ e,M.ext_mem j t g.2,M.ext_mem i t g.1]
    exact M.along i j e _ g.1 g.2 t
  exact ⟨x,y,n,f x hx,f y hy⟩

def flight (h0 : A.At 0 σ (Front.dial r (Twelve.home I))) : Flight Z S U where
  base p := M.hold (bent I σ) (.inl p)
  leaf i := M.hold (bent I σ) (.inr i)
  keeps s i := M.fixed h0 (i:=.inl (before s i)) (j:=.inl (some (s,i))) ⟨s,i,rfl,rfl⟩
  pins b := M.fixed h0 (i:=.inl (Z.D.mount b)) (j:=.inr b) rfl

theorem start : (M.flight h0).starts (bent I σ) u := by
  constructor
  · intro i p
    simp only [flight,hold,place,Homeomorph.trans_apply,M.ext_start,frameAt,Sum.elim_inl,
      Sum.elim_inr,leafAt,Carrier.thenDo,Carrier.turn_applies]
  · intro s i p
    simp only [flight,hold,place,Homeomorph.trans_apply,M.ext_start,frameAt,Sum.elim_inl]
    rcases p with ⟨x,y,z⟩
    change (plateAt Z S (bent I σ) (some (s,i))).f (coords ⟨x,y,z⟩) = _
    rw [ref,assemble,Axis.act,ref]
    rfl

theorem blade (b : Blade I) {x} (h : x ∈ Front.blade Z S b) (t : U) :
    ((M.flight h0).leaf b).f t (coords (material Z S b x)) =
      (M.sheet (.inr b)).f t (site A (.inr b) x) := by
  rw [← M.ext_mem _ _ (site_mem A (i:=.inr b) h),startBlade A h0]
  rfl

theorem root_end (P : Point) : (M.flight h0).root.f v P = P := by
  have w : ∀ p ∈ (A.build.panel (Scheme.root I)).front, (M.sheet (Scheme.root I)).f u p = (M.sheet (Scheme.root I)).f v p := by
    intro p hp
    rw [M.home _ _ hp]
    obtain ⟨x,hx,rfl⟩ := (A.start_front (Scheme.root I) p).mp hp
    rw [show (Z.transport A.get (Scheme.root I)).f (Z.spatial S (Front.finish Z S) (Scheme.root I) x) =
      site A (Scheme.root I) x from rfl,M.endAt _ _ hx]
    unfold site
    rw [transport,Z.walk_root]
    rfl
  have z : (plateAt Z S (bent I σ) none).f P = P := by
    rw [carried]
    rfl
  change (M.extAt (Scheme.root I)).f v ((plateAt Z S (bent I σ) none).f P) = P
  rw [z]
  exact (M.sheet _).stationary _ _ _ w P

#print axioms start
#print axioms root_end
end Film
end FreeNet.Distributed.Twelve.Hinge
