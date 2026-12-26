import PolygonOrtho
import DockFrame
import RadialFrame

noncomputable section
namespace SaddlePolygon.Ortho
open SaddleKin
open SaddleShell (mix3 sqDist Placement)

abbrev Pt := SaddleShell.Point

theorem basis_mix (F : Frame) (p q : Pt) (u : ℝ) :
    F.basis (mix3 p q u) = mix3 (F.basis p) (F.basis q) u := by
  change F.localize (Frame.xyz (mix3 p q u)) =
    mix3 (F.localize (Frame.xyz p)) (F.localize (Frame.xyz q)) u
  simp only [mix3,Frame.xyz,Frame.localize,sub,dot,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem symm_mix (F : Frame) (p q : Pt) (u : ℝ) :
    F.basis.symm (mix3 p q u) = mix3 (F.basis.symm p) (F.basis.symm q) u := by
  apply F.basis.injective
  rw [Homeomorph.apply_symm_apply,basis_mix,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

theorem symm_rigid (F : Frame) (p q : Pt) :
    sqDist (F.basis.symm p) (F.basis.symm q) = sqDist p q := by
  rw [← F.rigid,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

structure Slice where
  frame : Frame
  space : Point → Pt
  embedded : Function.Injective space
  planar : ∀ p, (frame.basis (space p)).2.1 = 0
  affine : ∀ p q u, frame.basis (space (mix p q u)) =
    mix3 (frame.basis (space p)) (frame.basis (space q)) u

namespace Slice
variable (S : Slice)

def coords (p : Point) : Point :=
  ((S.frame.basis (S.space p)).1,(S.frame.basis (S.space p)).2.2)

theorem read (p : Point) : S.frame.basis (S.space p) = ((S.coords p).1,0,(S.coords p).2) :=
  Prod.ext rfl (Prod.ext (S.planar _) rfl)

def chart : Chart where
  f := S.coords
  affine p q u := by unfold coords; rw [S.affine]; rfl
  inj := by
    intro p q h
    apply S.embedded
    apply S.frame.basis.injective
    rw [S.read,S.read q,h]

theorem metric (p q : Point) :
    ((S.chart.f p).1-(S.chart.f q).1)^2 + ((S.chart.f p).2-(S.chart.f q).2)^2 =
      sqDist (S.space p) (S.space q) := by
  rw [← S.frame.rigid,S.read,S.read q]
  simp [sqDist,chart]

def place : Placement where
  f x := S.frame.basis.symm (x.1,x.2.2,x.2.1)
  cont := by fun_prop
  rigid p q := by rw [symm_rigid]; simp only [sqDist]; ring
  affine p q u := symm_mix S.frame (p.1,p.2.2,p.2.1) (q.1,q.2.2,q.2.1) u

def front (p : Point) : Pt := ((S.chart.f p).1,(S.chart.f p).2,0)

theorem place_front (p : Point) : S.place.f (S.front p) = S.space p := by
  apply S.frame.basis.injective
  change S.frame.basis (S.frame.basis.symm ((S.coords p).1,0,(S.coords p).2)) = _
  rw [Homeomorph.apply_symm_apply,S.read]

end Slice

open FreeNet
variable {E V : Type} [Fintype E] [Fintype V]

def base (E V : Type) [Fintype E] [Fintype V] : Slice where
  frame := landing E V
  space p := coords (Root.lift E V p)
  embedded := by
    intro x y h
    have a := congrArg Prod.fst h
    have b := congrArg (fun p : Pt => p.2.1) h
    exact Prod.ext a b
  planar p := by
    have h : Q (1/(rho E V)^3) ((rho E V)^10) (landing E V).origin = 0 := by
      simp [landing,dockFrame,acrossOrigin,Q]
    rw [frame_height _ rfl h]
    change Q _ _ (Root.lift E V p) / _ = _
    simp [Root.lift,Q]
  affine p q u := by
    rw [← basis_mix]
    congr 1
    simp only [coords,Root.lift,mix3,mix,Prod.mk.injEq]
    exact ⟨trivial,trivial,by ring⟩

theorem base_read (p : Point) :
    (landing E V).basis (coords (Root.lift E V p)) =
      (((base E V).chart.f p).1,0,((base E V).chart.f p).2) :=
  (base E V).read p

theorem original_affine (i : Pin E V) (p q : Point) (u : ℝ) :
    coords (original i (mix p q u).1 (mix p q u).2) =
      mix3 (coords (original i p.1 p.2)) (coords (original i q.1 q.2)) u := by
  cases i <;> ext <;> simp only [original,Layout.ptL,Layout.ptR,mix3,mix,coords] <;> ring

theorem moved_affine (i : Pin E V) (b : Angles E V) (p q : Point) (u : ℝ) :
    (axisFrame i).basis (coords (moved b i (mix p q u).1 (mix p q u).2)) =
      mix3 ((axisFrame i).basis (coords (moved b i p.1 p.2)))
        ((axisFrame i).basis (coords (moved b i q.1 q.2))) u := by
  rw [whole_frame,whole_frame i b p.1,whole_frame i b q.1,original_affine,basis_mix]
  simp only [circleMap,mix3,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

theorem moved_inj (x : Pin E V → ℝ) (i : Pin E V) :
    Function.Injective (fun p : Point => coords (moved (asSpin x) i p.1 p.2)) := by
  intro p q h
  have e := congrArg Frame.xyz h
  change moved (asSpin x) i p.1 p.2 = moved (asSpin x) i q.1 q.2 at e
  rw [placed,placed] at e
  have k := full_inj (b:=asSpin x i) (d:=(rig E V).dir i) (circle _ (x i)) (pivot i) e
  cases i with
  | inl l => exact Prod.ext (congrArg SaddleKin.V.y k) (congrArg SaddleKin.V.z k)
  | inr k' => exact Prod.ext (congrArg SaddleKin.V.x k) (congrArg SaddleKin.V.z k)

#print axioms SaddlePolygon.Ortho.Slice.metric
#print axioms SaddlePolygon.Ortho.base
#print axioms SaddlePolygon.Ortho.moved_affine

end SaddlePolygon.Ortho
