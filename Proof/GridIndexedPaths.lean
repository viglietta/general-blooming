import GridIndexedZigzag
import GridIndexedScale

namespace SaddleMount.TrianglePair.Wing.Zig
open ExplicitNormal EffectivePlane Approx Approx.Quant Approx.Grid
open TriangleTree.Balance.Zigzag TriangleTree.Deform

variable {α : Type} {n k B p K e : ℕ} {r : Bool → ℕ → α} {s : Boundary}
    {g : α → V} {f : α → R}

def Launched (g : α → V) (K k : ℕ) (s : Boundary) : List (Window α) → Prop
  | [] => True
  | w::ws => Initialized w g K k s ∧ Finished g K k (w.launch g K s) ws

def budget (B p n k : ℕ) := launchBits k B p n

def source (g : α → V) (r : Bool → ℕ → α) (n : ℕ) :=
  Tagged.quad (lift ∘ g) (r false n) (r false 0) (r true n) (r true 0)

theorem launch (q : Robust e B p f g) (u : Unique r n)
    (a : Acc (budget B p n k) s (source g r n)) (lim : budget B p n k ≤ K) :
    Launched g K k s (line r n) := by
  have j := valid u
  generalize h : line r n = l at j ⊢
  cases l with
  | nil => trivial
  | cons w ws =>
    obtain ⟨c,d,x,y⟩ := first h
    have le : ws.length ≤ n := by
      have z := congrArg List.length h
      simp only [line,List.length_map,List.length_finRange,List.length_cons] at z
      omega
    have b : launchBits k B p ws.length ≤ budget B p n k :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) _
    apply initialize_all q j _ (b.trans lim)
    rw [Window.starting,c,d,x,y]
    exact a.lower b

end SaddleMount.TrianglePair.Wing.Zig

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


open Clear.Order.Layout (rep bound limits)
open SaddleKin (Side)

def represent {n : ℕ} (d : Side) (u : Fin (2*n+4) → Identifier I)
    (c : Bool) (i : ℕ) : Site I := (c,u (Fill.index (2*n+3) (rep d n i)))

theorem represent_unique {n : ℕ} (d : Side) {u : Fin (2*n+4) → Identifier I}
    (hu : Function.Injective u) : Wing.Zig.Unique (represent I d u) n := by
  intro b c i j hi hj h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  have v := congrArg Fin.val (hu f)
  have bound' (j : ℕ) : rep d n j ≤ 2*n+3 := by
    have := (bound d n j).trans (limits d n).2
    omega
  rw [Fill.index_value (bound' i),Fill.index_value (bound' j)] at v
  refine ⟨e,?_⟩
  rcases lt_trichotomy i j with l|l|l
  · exact ((Clear.Order.Layout.inc d l hj).ne v).elim
  · exact l
  exact ((Clear.Order.Layout.inc d l hi).ne v.symm).elim

def leftReps := represent I .left (leftID I)
def rightReps := represent I .right (rightID I)

def count : Bool → ℕ
  | false => Fintype.card (A I)
  | true => Fintype.card (B I)

def rail : Bool → Bool → ℕ → Site I
  | false => leftReps I
  | true => rightReps I

theorem unique_rail (b : Bool) : Wing.Zig.Unique (rail I b) (count I b) := by
  cases b
  · exact represent_unique I .left (leftID_inj I)
  exact represent_unique I .right (rightID_inj I)

theorem rail_ends (b : Bool) (c : Bool) :
    rail I b c (count I b) = (c,if b then highID I else lowID I) ∧
    rail I b c 0 = (c,if b then eastID I else westID I) := by
  cases b
  · let n := Fintype.card (A I)
    simp only [rail,count,leftReps,represent,Clear.Order.Layout.last,
      Clear.Order.Layout.first _ (left_size I),Bool.false_eq_true,ite_false,lowID,axisLo_left]
    exact ⟨congrArg (fun v => (c,leftID I v)) (Fin.ext (Fill.index_value (show 2*n+1 ≤ 2*n+3 by omega))),
      congrArg (fun v => (c,leftID I v)) (Fin.ext (Fill.index_value (show 0 ≤ 2*n+3 by omega)))⟩
  let n := Fintype.card (B I)
  simp only [rail,count,rightReps,represent,Clear.Order.Layout.last,
    Clear.Order.Layout.first _ (right_size I),ite_true]
  exact ⟨congrArg (fun v => (c,rightID I v)) (Fin.ext (Fill.index_value (show 2*n ≤ 2*n+3 by omega))),
    congrArg (fun v => (c,rightID I v)) (Fin.ext (Fill.index_value (show 0 ≤ 2*n+3 by omega)))⟩

def spanCount := count I false + count I true

def paths (b : Bool) := Wing.Zig.line (rail I b) (count I b)

def pathBits (B p h : ℕ) := Hub.bits B p (Wing.Zig.budget B p (spanCount I) h)

variable {e B p h K : ℕ} {g : Points I} {f : Site I → R} {n m : V}

theorem port_source (g : Points I) (b : Bool) :
    Wing.Zig.source g (rail I b) (count I b) = (hub I).target g b b := by
  rw [Wing.Zig.source,(rail_ends I b false).1,(rail_ends I b false).2,
    (rail_ends I b true).1,(rail_ends I b true).2]
  cases b <;> rfl

theorem long_paths (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) (b : Bool) :
    let init := (hub I).port g K n m b b
    Quant.Acc h init (Wing.Zig.source g (rail I b) (count I b)) ∧
      Wing.Zig.Launched g K h init (paths I b) := by
  let l := Wing.Zig.budget B p (spanCount I) h
  have a := hub_ports I q s lim b b
  rw [← port_source] at a
  have t : count I b ≤ spanCount I := by cases b <;> unfold spanCount <;> omega
  have lo : Wing.Zig.budget B p (count I b) h ≤ l :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ t) _) _
  have high : l ≤ K := (Hub.more_le B p l).trans ((Hub.more_le _ _ _).trans
    ((Hub.more_le _ _ _).trans lim))
  exact ⟨a.lower (by unfold Wing.Zig.budget Wing.launchBits; omega),
    Wing.Zig.launch q (unique_rail I b) (a.lower lo) (lo.trans high)⟩

#print axioms long_paths
end TriangleTree.Book.Jacket.Repaired
end
