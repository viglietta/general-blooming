import SolverFanMotion
import SolverSampleStations
import SolverSampleAxes

noncomputable section
namespace TriangleTree.Blade
open Crossing FanSample
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open SaddleShell (Placement)
open scoped Classical
set_option synthInstance.maxSize 512

variable {m : ℕ} {C D : Chain m} {P : Placement} {s u H : ℝ} {b : Bool}

abbrev Recorded (C : Chain m) (i : Fin m) (c : Crossing.Chart)
    (u H s : ℝ) (b : Bool) (P : Placement) : Prop :=
  ∃ W : MotionData c.r H,
    C.face i.succ = c.moving W s b P ∧
    W.f = u*(C.pose.signal (1/c.r^40) c.r i.castSucc*c.r^44) ∧
    W.g = u*(C.pose.signal (1/c.r^40) c.r i.succ*c.r^44)

theorem Chain.record (g : Isometric C.pose D.pose) (plane : Planar D.pose)
    (c : Crossing.Chart) (i : Fin m) (site : D.face i.succ = c.triangle b)
    (a : Budget D.pose c.r (1/c.r^40) u H)
    (axes : D.pose.axes b c.r H) (u0 : 0 ≤ u)
    (loc : C.face 0 = transport P (transport (c.pivot s b) (D.face 0)))
    (cost : C.pose.cost (1/c.r^40) (c.r^44) ≤ 10000) :
    Recorded C i c u H s b P := by
  obtain ⟨W,eq,d,e⟩ := Chain.motion g loc plane a cost axes u0 i
  rw [site] at eq
  exact ⟨W,eq,d,e⟩

theorem terminal {c : Crossing.Chart} {i : Fin m}
    (h : Recorded C i c u H s b P) (a : i.succ = Fin.last m) :
    ∃ W : MotionData c.r H,
      C.face (Fin.last m) = c.moving W s b P ∧
      W.g = u*(C.pose.cost (1/c.r^40) (c.r^44)*c.r^44) := by
  obtain ⟨W,z,_,e⟩ := h
  rw [a] at z e
  exact ⟨W,z,e⟩

variable {k : ℕ} {K : SingleCut.Instance k} {r d t Z : ℝ}
    (S : Space r (Fintype.card (A K))) (T : Space r (Fintype.card (B K))) (z : |d| ≤ 3)
    (i : A K) (j : B K) (hit : occupied K (plan K) i j)

theorem rowMotion {F : Chain (rowTurns i)}
    (c : (Profile.station d i j).1.Covers t) (p : 0 < Z)
    (g : Isometric F.pose (rowChart S T z i).chain.pose)
    (loc : F.face 0 = transport P (transport (((leftSite S T z i j).setup c p).pivot s false)
      ((rowChart S T z i).chain.face 0)))
    (cost : F.pose.cost (1/r^40) (r^44) ≤ 10000) :
    Recorded F (rowSlot i j hit) ((leftSite S T z i j).setup c p)
      ((leftChain (K:=K) S).time (orderL K i).val) (bound K) s false P :=
  Chain.record (C:=F) (D:=(rowChart S T z i).chain) (b:=false) (P:=P) (s:=s)
    g (rowChart S T z i).planar ((leftSite S T z i j).setup c p) (rowSlot i j hit)
    ((rowTest S T z i j hit).trans (leftTriangle_eq S T z i j c p).symm)
    (rowProjected S T z i).budget (rowAxes S T z i)
    (zero_le_one.trans (times (leftChain (K:=K) S) (orderL K i).isLt.le).1) loc cost

theorem colMotion {F : Chain (colTurns j)}
    (c : (Profile.station d i j).2.Covers t) (p : 0 < Z)
    (g : Isometric F.pose (colChart S T z j).chain.pose)
    (loc : F.face 0 = transport P (transport (((rightSite S T z i j).setup c p).pivot s true)
      ((colChart S T z j).chain.face 0)))
    (cost : F.pose.cost (1/r^40) (r^44) ≤ 10000) :
    Recorded F (colSlot i j hit) ((rightSite S T z i j).setup c p)
      ((rightChain (K:=K) T).time ((orderR K j).val+1)) (bound K) s true P :=
  Chain.record (C:=F) (D:=(colChart S T z j).chain) (b:=true) (P:=P) (s:=s)
    g (colChart S T z j).planar ((rightSite S T z i j).setup c p) (colSlot i j hit)
    ((colTest S T z i j hit).trans (rightTriangle_eq S T z i j c p).symm)
    (colProjected S T z j).budget (colAxes S T z j)
    (zero_le_one.trans (times (rightChain (K:=K) T) (orderR K j).isLt).1) loc cost

#print axioms rowMotion
#print axioms colMotion
end TriangleTree.Blade
