import StripPositiveClear
import DividerSpineRouting
import DividerSpineInvariantInput
import DividerTrial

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
open DividerTree.Slabs

def reframe {J K : Joint} {A B : Plate μ t} (f : J.Fit A B)
    (e : K.frame = J.frame) (d : K.start = J.start) : K.Fit A B where
  parent := f.parent
  child := f.child
  left P := by rw [e]; exact f.left P
  right P := by rw [e,d]; exact f.right P
  pShift := d.symm ▸ f.pShift
  cShift := d.symm ▸ f.cShift
  pThin := f.pThin
  cThin := f.cThin

structure Shell (B : Setup Z S ε M) (μ t η : ℝ) where
  plate : Tile I → Plate μ t
  noBridge : ∀ i, i ≠ Scheme.root I → (plate i).fixed = none
  fit : ∀ i j, Z.link i j → (B.get (direct Z S) j).Fit (plate i) (plate j)
  far : 100*μ < η
  traced : ∀ i, ∀ P ∈ (plate i).front, Traced Z S ε i P
  spare : (plate (Scheme.root I)).Edge
  fixed : (plate (Scheme.root I)).fixed = some spare
  equal : ∀ k, 0 < ((plate (Scheme.root I)).K k).shift →
    ((plate (Scheme.root I)).K k).shift = ((plate (Scheme.root I)).K spare).shift
  bridge : ∀ P, (B.F (Scheme.root I)).basis ((plate (Scheme.root I)).E.f P) =
    SaddleShell.bridgeCoordinates ((plate (Scheme.root I)).K spare) P

namespace Shell
variable {B : Setup Z S ε M} (H : Shell B μ t η) (A : Script Z S)

def tree : Tree (Tile I) μ t where
  plate := H.plate
  hub := Scheme.root I
  noBridge := H.noBridge
  edge := Z.link
  parent := Z.predecessor
  joint := B.get A
  path := B.walk A
  root := B.root A
  path_eq _ _ := B.step A
  fit i j e := reframe (H.fit i j e)
    ((B.frame A j).trans (B.frame _ j).symm)
    ((B.initial A j).trans (B.initial _ j).symm)
  η := η
  far := H.far

theorem foot {P : Point} (p : P ∈ (H.plate (Scheme.root I)).foot) :
    ((B.F (Scheme.root I)).basis P).1 = 0 := by
  obtain ⟨k,hk,x,y,m,rfl⟩ := p
  rw [H.fixed] at hk
  obtain rfl := Option.some.inj hk
  rw [H.bridge]
  have w := m.2
  simp only [SaddleShell.bridgeCoordinates,SaddleShell.excess]
  unfold SaddleShell.Side.slack at w
  linarith only [w]

theorem safe (b : Budget Z S ε M η) (h : u ∈ UnitRange) (g : Front.Stage Z S (A.q u)) :
    (H.tree A).Safe u where
  active _ j _ := B.active A h j
  shallow _ _ e := B.shallow A h b.small b.shallow e
  clear i j d P p Q q := B.clear A (t:=t) b h g d.1 d.2.1 d.2.2
    (H.traced i P p) (H.traced j Q q)
  foot i ne P hp Q hq := dock_apart (P:=P) b.pos.le (H.foot hp)
    (B.dock A (t:=t) b h g ne (H.traced i Q hq))

theorem first_safe (b : Budget Z S ε M η) : (H.tree A).Safe 0 := by
  apply H.safe A b ⟨le_rfl,zero_le_one⟩
  rw [A.start]
  exact Front.start_stage Z S

theorem last_safe (b : Budget Z S ε M η) : (H.tree A).Safe 1 := by
  apply H.safe A b ⟨zero_le_one,le_rfl⟩
  rw [A.finish]
  exact Front.stop_stage Z S

def dock (b : Budget Z S ε M η) : (H.tree A).Bridge where
  edge := H.spare
  fixed := H.fixed
  equal := H.equal
  frame := (B.F (Scheme.root I)).basis
  rigid := (B.F (Scheme.root I)).rigid
  root := H.bridge
  far i ne P hp := B.dock A (t:=t) b ⟨zero_le_one,le_rfl⟩
    (by rw [A.finish]; exact Front.stop_stage Z S) ne (H.traced i P hp)

def actual (b : Budget Z S ε M η) : Actual Z.D.mount (H.tree A) where
  hub := rfl
  adj := by
    intro i j
    change Z.link i j ↔ _
    rcases i with p|d <;> rcases j with x|e
    · exact Scheme.ordered_iff p x
    · exact eq_comm
    · rfl
    · rfl
  dock := H.dock A b

theorem flight (b : Budget Z S ε M η) (yes : I.canReverse) :
    ∃ a : Script Z S, (H.actual a b).ExactBloom := by
  obtain ⟨a,h⟩ := scripted Z S yes
  exact ⟨a,(H.actual a b).bloom (fun u p => H.safe a b p (h u p))⟩

#print axioms safe
#print axioms flight
end Shell
end SaddleMount.Strip.Positive
end
