import GridIndexedRoot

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
namespace Short
open SaddleMount.TrianglePair.Wing.Zig (Panel)
variable {g : Points I} {f : Site I → R} {K e h B p : ℕ} {n m : V}

def calculate (g : Points I) (K : ℕ) (n m : V) : ℕ → Piece I → Stamp I
  | 0,t => seed I g K n m t
  | j+1,t => if depth I t = 0 then seed I g K n m t
      else extend I g K t (calculate g K n m j (prev I t))

def result (g : Points I) (K : ℕ) (n m : V) (t : Piece I) :=
  calculate I g K n m (depth I t) t

theorem sufficient (g : Points I) (K : ℕ) (n m : V) {t : Piece I} {j : ℕ}
    (h : depth I t ≤ j) :
    calculate I g K n m j t = result I g K n m t := by
  cases j with
  | zero => unfold result; rw [Nat.eq_zero_of_le_zero h]
  | succ j =>
    by_cases d : depth I t = 0
    · simp [calculate,result,d]
    have e := drops I d
    have p : depth I t = (depth I t - 1)+1 := by omega
    have b := sufficient g K n m (t:=prev I t) (j:=j) (by omega)
    rw [calculate,ite_eq_right d,b]
    unfold result
    rw [p,calculate,ite_eq_right d]
    have aux : ∀ i ≤ j, depth I (prev I t) ≤ i →
        calculate I g K n m i (prev I t) = result I g K n m (prev I t) := by
      intro i u l
      exact sufficient g K n m l
    exact congrArg (extend I g K t) (aux _ (by omega) (by omega)).symm
termination_by j

theorem at_root (g : Points I) (K : ℕ) (n m : V) {t : Piece I} (d : depth I t = 0) :
    result I g K n m t = seed I g K n m t := by simp [result,d,calculate]

theorem inherited_result (g : Points I) (K : ℕ) (n m : V) {t : Piece I} (d : depth I t ≠ 0) :
    result I g K n m t = extend I g K t (result I g K n m (prev I t)) := by
  have e : depth I t = (depth I t - 1)+1 := by omega
  have w := drops I d
  conv => lhs; unfold result; rw [e,calculate,ite_eq_right d]
  rw [sufficient I g K n m (t:=prev I t) (by omega)]

def target (B p h : ℕ) (t : Piece I) := h+(17-depth I t)*toll B p

def allowance (B p h : ℕ) := pathBits I B p (h+17*toll B p)

theorem lower {t : Piece I} {D : Stamp I} {j : ℕ} (v : Good I g h t D) (a : j ≤ h) :
    Good I g j t D :=
  ⟨fun i => (v.close i).trans (Quant.step2_down a),v.pins,v.plates,v.walls⟩

theorem resolve (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : allowance I B p h ≤ K) (t : Piece I) :
    Good I g (target I B p h t) t (result I g K n m t) := by
  by_cases d : depth I t = 0
  · rw [at_root I _ _ _ _ d,target,d]
    exact seed_good I q s lim d
  have u := resolve q s lim (prev I t)
  have f := drops I d
  have z := depth_bound I t
  have le : target I B p h t + toll B p ≤ target I B p h (prev I t) := by
    unfold target
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have m₁ : target I B p h (prev I t) ≤ h+17*toll B p :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
  have m₂ : h+17*toll B p ≤ allowance I B p h := by
    unfold allowance pathBits Hub.bits Hub.more Quant.need Quant.edgeBits Wing.Zig.budget Wing.launchBits
    omega
  rw [inherited_result I _ _ _ _ d]
  exact extend_good I q (le.trans (m₁.trans (m₂.trans lim))) d (lower I u le)
termination_by depth I t
decreasing_by exact drops I d

theorem final_good (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : allowance I B p h ≤ K) (t : Piece I) : Good I g h t (result I g K n m t) :=
  lower I (resolve I q s lim t) (Nat.le_add_right ..)

theorem copy (g : Points I) (K : ℕ) (n m : V) (t : Piece I)
    (ne : tag I t ≠ (half I).root) (x : Identifier I) (v : x ≠ (half I).tip (tag I t))
    (c : Bool) :
    (result I g K n m t).P (c,x) = (result I g K n m (prev I t)).P (c,x) := by
  by_cases d : depth I t = 0
  · have u := Nat.eq_zero_of_le_zero ((rank_drops I t ne).1.trans (le_of_eq d))
    rw [at_root I _ _ _ _ d,at_root I _ _ _ _ u,seed_points,seed_points]
  rw [inherited_result I _ _ _ _ d]
  exact unaffected I (t:=t) (e:=(c,x)) (v.trans_eq (fresh I t (local_step I d)).2.1.symm)

#print axioms final_good
#print axioms copy
end Short
end TriangleTree.Book.Jacket.Repaired
end
