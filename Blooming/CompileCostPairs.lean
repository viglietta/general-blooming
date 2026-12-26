import CompileCost
import CompilePivotCost
import CompileSweepCost

namespace FiniteDrawing.Compile
open Sweep Occurrence SaddleShell
variable {V : Type} {b k : ℕ}

def coef := 5^7*3
def termCap := 5^18*(coef+2)
def hullCost (n : ℕ) := 1 + (16*(n+1))^7
def uniqCost (n : ℕ) := timesAll n (2+hullCost n)
def lawCost (n : ℕ) := 2+uniqCost n+(2+uniqCost n+5)
def impCost (n m : ℕ) := 2 + hullCost n + m
def fourCost (n m : ℕ) := impCost n (impCost n (impCost n (impCost n m)))
def sixCost (m : ℕ) := (22*(1+m))^(2^18)
def twins (n m : ℕ) := timesAll n (timesAll n (sixCost m))
def lite (b : ℕ) (P : Mark V 18) :=
  compact b 1 P.1 ∧ compact b 1 P.2.1 ∧ compact b 1 P.2.2
theorem slot_lite (i j k : Fin 18) :
    lite b (V:=V) (.slot i,.slot j,.slot k) := by
  have h : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
  have a (i : Fin 18) : compact b 1 (Line.slot (V:=V) i) := by
    refine ⟨⟨Nat.zero_le _,le_rfl⟩,fun j => ?_⟩
    by_cases e : i = j <;> simp [Line.slot,e,short,small,nodes,h]
  exact ⟨a _,a _,a _⟩

theorem univ_bound {n u : ℕ} {p : Block V n} (r : Cost (compact b u) k p) :
    Cost (short b (5^n*(u+2))) ((22*(1+k))^(2^n)) (forallBlock p) := by
  refine ⟨(forallBlock_size p).trans ?_,forallBlock_bounded (p:=p) r.terms⟩
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left r.size 1)) _

theorem six_cost (f : Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 →
    Block V 18) (h : ∀ p q u v t s, lite b p → lite b q → lite b u → lite b v →
    lite b t → lite b s → Cost (compact b coef) k (f p q u v t s)) :
    Cost (short b termCap) (sixCost k) (bindSix f) := by
  have r := h _ _ _ _ _ _ (slot_lite 0 1 2) (slot_lite 3 4 5) (slot_lite 6 7 8)
    (slot_lite 9 10 11) (slot_lite 12 13 14) (slot_lite 15 16 17)
  unfold bindSix sixCost termCap
  exact univ_bound r

theorem line_diff {p q : Line V 18} (l : compact b 1 p) (r : compact b 1 q) :
    compact b coef (p.sub q) := by
  have a {f g : Poly V} (l : short b 1 f) (r : short b 1 g) :
      short b coef (f.add ((Poly.lit (-1)).mul g)) :=
    ⟨(delta_short l r).1,(delta_short l r).2.trans (by decide)⟩
  exact ⟨a l.1 r.1,fun i => a (l.2 i) (r.2 i)⟩

variable {p q : Mark V 18}
theorem agree_cost (hp : lite b p) (hq : lite b q) :
    Cost (compact b coef) 5 (agree p q) :=
  ⟨le_rfl,line_diff hp.1 hq.1,line_diff hp.2.1 hq.2.1,line_diff hp.2.2 hq.2.2⟩

variable {x : Binary.File} {a y c : Corners (V:=V) x}
theorem hull_mono {m n : ℕ} (h : m ≤ n) : hullCost m ≤ hullCost n :=
  Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)) _) 1

theorem graph_cost (ha : pureRows x b a) (hy : pureRows x b y) (d : Face x)
    (hp : lite b p) (hq : lite b q) :
    Cost (compact b coef) (hullCost (width x)) (graphTest (a d) (y d) p q) :=
  ⟨(graphTest_size _ _ _ _).trans (hull_mono (cols x d)),graphTest_cover (ha d) (hy d) hp hq⟩

theorem unique_cost (ha : pureRows x b a) (hp : lite b p) (d : Face x) :
    Cost (compact b coef) (uniqCost (width x)) (distinctAt x a p d) := by
  apply repeatCost (rows x)
  intro i
  split
  · exact ⟨Nat.le_add_right _ _,trivial⟩
  have le := (insideTest_size (a i) p).trans (hull_mono (cols x i))
  exact ⟨(Nat.add_le_add (by decide : 1 ≤ 2) le),insideTest_cover (ha i) hp⟩

theorem legal_cost (ha : pureRows x b a) (hp : lite b p) (hq : lite b q)
    (r : ContactPolicy) (d e : Face x) :
    Cost (compact b coef) (lawCost (width x)) (legalAt x a r d e p q) := by
  cases r with
  | original => exact (agree_cost hp hq).widen (by unfold lawCost; omega)
  | openFaces =>
    refine (unique_cost ha hp d).arrow ((unique_cost ha hq e).arrow ?_)
    split <;> exact ⟨by simp [trueF,Test.size],trivial⟩

theorem keep_cost (ha : pureRows x b a) (hc : pureRows x b c) (hy : pureRows x b y) :
    Cost (short b termCap) (twins (width x) (fourCost (width x) 5)) (keepTest x a c y) := by
  apply repeatCost (rows x)
  intro d
  apply repeatCost (rows x)
  intro e
  apply six_cost
  intro p q u v t s hp _ hu hv ht _
  exact (graph_cost ha hc d hp ht).arrow ((graph_cost ha hc e hp ht).arrow
    ((graph_cost ha hy d hp hu).arrow ((graph_cost ha hy e hp hv).arrow (agree_cost hu hv))))

theorem safe_cost (ha : pureRows x b a) (hy : pureRows x b y) (r : ContactPolicy) :
    Cost (short b termCap) (twins (width x) (impCost (width x)
      (impCost (width x) (lawCost (width x))))) (safeTest x a y r) := by
  apply repeatCost (rows x)
  intro d
  apply repeatCost (rows x)
  intro e
  apply six_cost
  intro p q u v t s hp hq hu _ _ _
  exact (graph_cost ha hy d hp hu).arrow ((graph_cost ha hy e hq hu).arrow
    (legal_cost ha hp hq r d e))

theorem target_cost (ha : pureRows x b a) (hc : pureRows x b c) (hy : pureRows x b y) :
    Cost (short b termCap) (twins (width x) (fourCost (width x) 25)) (targetTest x a c y) := by
  apply repeatCost (rows x)
  intro d
  apply repeatCost (rows x)
  intro e
  apply six_cost
  intro p q u v t s hp hq hu hv ht hs
  have i := agree_cost hu hv
  have j := agree_cost ht hs
  exact (graph_cost ha hy d hp hu).arrow ((graph_cost ha hy e hq hv).arrow
    ((graph_cost ha hc d hp ht).arrow ((graph_cost ha hc e hq hs).arrow
      ((i.arrow j).both (j.arrow i)))))
#print axioms target_cost
end FiniteDrawing.Compile
