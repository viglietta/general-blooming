import GridIndexedPorts
import IntegerTriangleIndexed
import GridAnchoredRational

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 640000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing (Hub)
open TriangleTree.Deform

def hub : Hub (Site I) :=
  ⟨(false,lowID I),(false,highID I),(false,westID I),(false,eastID I),
   (true,lowID I),(true,highID I),(true,westID I),(true,eastID I)⟩

theorem hub_proper : (hub I).Proper := by
  obtain ⟨a,b,c,d,e,f⟩ := cardinal I
  constructor <;> simp [Four.distinct,hub,a.symm,a,b,d,d.symm,b.symm,c.symm,e.symm]

variable {e B p h K : ℕ} {g : Points I} {f : Site I → R} {n m : V}

structure Stance (g : Points I) (n m : V) : Prop where
  west : TrianglePair.Face (g (hub I).a) (g (hub I).b) (g (hub I).x) n
  east : TrianglePair.Face (g (hub I).a) (g (hub I).b) (g (hub I).w) m

def eight (g : Points I) (K : ℕ) (n : V) := pack I g ((hub I).rear g K n)

theorem hub_ready (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (l : Hub.bits B p h ≤ K) : Ready I (eight I g K n) g h := by
  have v := Hub.build q (hub_proper I) s.west.1 l
  obtain ⟨aa,bb,xx,ww,cc,dd,yy,zz⟩ := reading I g ((hub I).rear g K n)
  have r := centered I ((hub I).rear g K n) s.west s.east v.valid aa bb xx ww cc dd yy zz
  refine ⟨r,?_⟩
  rintro i ⟨b,t⟩ u
  have exact0 (j : Site I) : err (lift (g j)) (lift (g j)) ≤ step h ^ 2 := by
    simp [err,len,inner]; positivity
  unfold eight
  cases b
  · rw [left_labels] at t
    rcases t with rfl|rfl|rfl <;> cases u
    · rw [aa]; exact exact0 _
    · rw [cc]; exact v.lower
    · rw [bb]; exact exact0 _
    · rw [dd]; exact v.upper
    · rw [xx]; exact exact0 _
    rw [yy]; exact v.west
  rw [right_labels] at t
  rcases t with rfl|rfl|rfl <;> cases u
  · rw [aa]; exact exact0 _
  · rw [cc]; exact v.lower
  · rw [bb]; exact exact0 _
  · rw [dd]; exact v.upper
  · rw [ww]; exact exact0 _
  rw [zz]; exact v.east

theorem hub_ports (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (l : Hub.bits B p h ≤ K) (high east : Bool) :
    Quant.Acc h ((hub I).port g K n m high east) ((hub I).target g high east) :=
  Hub.ports (Hub.build q (hub_proper I) s.west.1 l) s.west s.east high east

theorem eight_front (g : Points I) (K : ℕ) (n : V) (i : Identifier I) :
    eight I g K n (false,i) = g (false,i) := by
  simp only [eight,pack,Bool.false_eq_true,ite_false,hub]
  split_ifs <;> simp_all

theorem anchored_shell (q : Grid.Robust (h+1) B p f g) (s : Stance I g n m) :
    ∃ Q : Points I, (∀ w, OnPlane Q (range (sewn I w))) ∧
      General (lift ∘ Q) ∧ (∀ i, dist (lift (Q i)) (f i) < step h) ∧
      ∀ i, marked I i → Q (false,i) = g (false,i) := by
  let K := Hub.bits B p (budget I (h+1+Grid.stableBits B p) B p)
  obtain ⟨Q,a,b,c,d⟩ := shell I q (eight I g K n) (hub_ready I q s le_rfl)
  exact ⟨Q,a,b,c,fun i t => (d i t false).trans (eight_front I g K n i)⟩

#print axioms anchored_shell
end TriangleTree.Book.Jacket.Repaired
end
