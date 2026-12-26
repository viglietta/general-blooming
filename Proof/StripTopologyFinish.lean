import StripTopologyPattern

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
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip (parameter span fresh path last radius shift bends
  path_error fresh_unit fresh_ne path_radius path_small parameter_large fresh_width)
open SaddleMount.Strip.Positive (Setup)
open ShellScale (tiny)
open Real

def rimDepth (k : ℕ) : ℚ := span (parameter k) ^ 2

theorem rimDepth_eq (k : ℕ) : (rimDepth k : ℝ) = rimWidth k ^ 2 := Rat.cast_pow _ _

namespace Pattern
variable {a n : Plane} {k j : ℕ} {ε M : ℝ}

theorem BentRim.path_edge (bs : List Plane) {δ E : ℚ}
    (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0)
    (h : bends δ bs a) (hE : 0 ≤ E) (drift : (bs.length:ℚ)^2 * δ ≤ E^2)
    (hr : 8*(E+1) ≤ parameter k) :
    BentRim (SaddleMount.Strip.last bs a) (path bs a (fresh (parameter k) a n)) (rimDepth k) (rimWidth k) := by
  obtain ⟨u,v,_⟩ := path_error bs ha (fresh_unit (parameter k) ha hn hp)
    (fresh_ne (parameter k) ha hn hp) h
  refine ⟨u,v,?_,?_⟩
  · have lo := (abs_le.mp (path_radius bs (by linarith : 2 ≤ parameter k)
      ha hn hp h hE drift)).1
    have q : (8:ℝ)*(E+1) ≤ parameter k := by exact_mod_cast hr
    linarith only [q,lo,show (0:ℝ) ≤ E by exact_mod_cast hE]
  rw [rimDepth_eq]
  exact path_small bs ha hn hp h hE drift hr

theorem BentRim.first_edge (k : ℕ)
    (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) :
    BentRim a (fresh (parameter k) a n) (rimDepth k) (rimWidth k) ∧
      shift a (fresh (parameter k) a n) (rimDepth k) = rimWidth k := by
  constructor
  · exact path_edge [] (δ:=0) (E:=0) (k:=k) ha hn hp (by trivial)
      le_rfl (by norm_num) (by linarith [parameter_large k])
  rw [rimDepth_eq]
  exact fresh_width (by linarith [parameter_large k] : 2 ≤ parameter k) ha hn hp

namespace Cladding
variable {P : Pattern J} {B : Setup (build J) (explicit_scale J) ε M}
    (D : P.Cladding (rimWidth k) (rimDepth k))

def shifts : Shifts P.assembly.blueprint (rimWidth k) (rimWidth k ^ 2) :=
  rimDepth_eq k ▸ D.field.welded.shifts

def built (h : P.located ε) (a : P.assembly.Aligned B) (b : P.assembly.Bent k)
    (d : ε ≤ tiny (targetBits J j)) (l : 10*box J ≤ M)
    (u : M ≤ 2^capacityBits J j) (p : targetBits J j ≤ k) :
    P.assembly.Built B j k :=
  ⟨P.locatedAt h,a.axis,a.base,a.dock,b,D.shifts,d,l,u,p⟩

include D in
theorem ready (h : P.located ε) (a : P.assembly.Aligned B) (b : P.assembly.Bent k)
    (d : ε ≤ tiny (targetBits J j)) (l : 10*box J ≤ M)
    (u : M ≤ 2^capacityBits J j) (p : targetBits J j ≤ k) :
    ∃ μ, width μ = rimWidth k ∧ depth μ = (rimDepth k : ℝ) ∧
      ∃ g : P.assembly.blueprint.Good μ (tiny (reserveBits J)) (arctan (2*rimWidth k)),
      let X := P.assembly.routing.shell g (a.landing (target_budget B d l u))
      Valid g.tree.solid g.tree.skin X.polygon ∧ X.layout.IsTree ∧ X.StrictDrawing ∧
      (∀ f, X.degree f ≤ 12) ∧
      Fintype.card X.layout.Face ≤ 14 * (1 + 2*groups J + Fintype.card (Blade J)) ∧
      (J.canReverse → ∀ rule, X.snapshot.data.Blooms rule) := by
  rw [rimDepth_eq]
  exact (D.built h a b d l u p).shell

#print axioms ready
#print axioms BentRim.first_edge
end Cladding
end Pattern
end PairedInteger.Strip.Topology
end
