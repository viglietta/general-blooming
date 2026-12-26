import PolygonBoundaryHinge
import PolygonBoundaryLabels
import Spare

noncomputable section
namespace SaddlePolygon.Root

open FreeNet
variable {E V : Type} [Fintype E] [Fintype V]

abbrev Label (E V : Type) := Option (Pin E V)

def T (E V : Type) [Fintype E] [Fintype V] := 1/(rho E V)^40

theorem T_pos (E V : Type) [Fintype E] [Fintype V] : 0 < T E V := by
  have := (tiny E V).pos
  unfold T
  positivity

def piece : Label E V → Set Point
  | none => FreeNet.spare (T E V)
  | some i => FreeNet.segment i

def center (i : Pin E V) := midpoint (rho E V) (ix i)
def F (i : Pin E V) := ((side i).mount (sc E V)).F (ix i)

def point (l : Label E V) (u : ℝ) : Point := match l with
  | none => ((-9+u)*T E V/10,(-8-u)*T E V/10)
  | some i => match side i with
    | .left => (F i (center i+(u-1/2)),center i+(u-1/2))
    | .right => (center i-(u-1/2),F i (center i-(u-1/2)))

def tip (l : Label E V) (b : Bool) := point l (if b then 1 else 0)
def generator (p : Label E V × Bool) := tip p.1 p.2

theorem piece_iff (l : Label E V) (v : Point) :
    v ∈ piece l ↔ ∃ u ∈ Set.Icc (0:ℝ) 1, point l u = v := by
  cases l with
  | none =>
    change (v.1 + v.2 = -17*T E V/10 ∧ -9*T E V/10 ≤ v.1 ∧ v.1 ≤ -8*T E V/10) ↔ _
    have ht := T_pos E V
    constructor
    · rintro ⟨eq,a,b⟩
      let u := (10*v.1+9*T E V)/T E V
      have hu : u*T E V = 10*v.1+9*T E V := div_mul_cancel₀ _ ht.ne'
      refine ⟨u,⟨div_nonneg (by linarith) ht.le,(div_le_one ht).mpr (by linarith)⟩,?_⟩
      apply Prod.ext <;> simp only [point] <;> linarith
    · rintro ⟨u,⟨hu,hv⟩,rfl⟩
      simp only [point]
      have h := mul_nonneg hu ht.le
      have k := mul_le_mul_of_nonneg_right hv ht.le
      exact ⟨by linarith,by linarith,by linarith⟩
  | some i =>
    change ((xy (side i) v).1 = F i (xy (side i) v).2 ∧
      |(xy (side i) v).2-center i| ≤ 1/2) ↔ _
    cases e : side i <;> simp only [xy,point,e,abs_le]
    · constructor
      · rintro ⟨eq,h₁,h₂⟩
        refine ⟨v.2-center i+1/2,⟨by linarith,by linarith⟩,?_⟩
        rw [show center i + (v.2-center i+1/2-1/2) = v.2 by ring,← eq]
      · rintro ⟨u,⟨hu,hv⟩,rfl⟩
        exact ⟨rfl,by simp only; linarith,by simp only; linarith⟩
    · constructor
      · rintro ⟨eq,h₁,h₂⟩
        refine ⟨center i-v.1+1/2,⟨by linarith,by linarith⟩,?_⟩
        rw [show center i - (center i-v.1+1/2-1/2) = v.1 by ring,← eq]
      · rintro ⟨u,⟨hu,hv⟩,rfl⟩
        exact ⟨rfl,by simp only; linarith,by simp only; linarith⟩

theorem tip_mem (l : Label E V) (b : Bool) : tip l b ∈ piece l := by
  rw [piece_iff]
  exact ⟨if b then 1 else 0,by split <;> simp,rfl⟩

theorem point_mix (l : Label E V) (u : ℝ) :
    point l u = (1-u) • tip l false + u • tip l true := by
  cases l with
  | none =>
    apply Prod.ext <;> simp [point,tip] <;> ring
  | some i =>
    cases e : side i <;> apply Prod.ext <;> simp [point,tip,e,F,SaddleKin.Chain.F,
      SaddleKin.line] <;> ring

theorem incl (l : Label E V) : piece l ⊆ root E V := by
  apply Set.Subset.trans _ (subset_convexHull ℝ _)
  cases l with
  | none => exact Set.subset_union_left
  | some i => exact fun _ hp => Or.inr (Set.mem_iUnion.mpr ⟨i,hp⟩)

theorem tip_root (l : Label E V) (b : Bool) : tip l b ∈ root E V :=
  incl l (tip_mem l b)

theorem hull (E V : Type) [Fintype E] [Fintype V] :
    convexHull ℝ (Set.range (generator (E:=E) (V:=V))) = root E V := by
  let S := Set.range (generator (E:=E) (V:=V))
  have inc (l : Label E V) : piece l ⊆ convexHull ℝ S := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := (piece_iff l v).mp hv
    have a (b : Bool) : tip l b ∈ convexHull ℝ S :=
      subset_convexHull ℝ S (Set.mem_range_self (f:=generator) (l,b))
    rw [point_mix]
    exact convex_convexHull ℝ S (a false) (a true) (sub_nonneg.mpr hu.2) hu.1 (by ring)
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull _ _)
    rintro x ⟨⟨l,b⟩,rfl⟩
    exact tip_root l b
  · apply convexHull_min _ (convex_convexHull _ _)
    exact Set.union_subset (inc none) (Set.iUnion_subset fun i => inc (some i))

theorem F_rat (i : Pin E V) (x : ℝ) (hx : RatVal x) : RatVal (F i x) := by
  have q : RatVal (rho E V) := (rational_rig (E:=E) (V:=V)).r
  have a := rational_axis (tiny E V) q (side i) (ix i)
  unfold F SaddleKin.Chain.F SaddleKin.line
  refine RatVal.plus ?_ (a.mul hx)
  simp only [SaddleKin.Side.mount,SaddleKin.chain,SaddleKin.chartI]
  apply intercept_rat
  all_goals try polyRat
  cases side i <;> simp only [SaddleKin.Side.base] <;> polyRat

theorem rational_point (l : Label E V) {u : ℝ} (hu : RatVal u) : RatPt (point l u) := by
  have q : RatVal (rho E V) := (rational_rig (E:=E) (V:=V)).r
  cases l with
  | none =>
    simp only [RatPt,point,T]
    constructor <;> polyRat
  | some i =>
    have hc : RatVal (center i) := ratMid q (RatVal.natural _)
    cases e : side i <;> simp only [RatPt,point,e] <;> constructor
    all_goals try apply F_rat
    all_goals polyRat

theorem rational_generator (p : Label E V × Bool) : RatPt (generator p) := by
  unfold generator tip
  apply rational_point
  split <;> polyRat

#print axioms SaddlePolygon.Root.hull
#print axioms SaddlePolygon.Root.rational_generator

end SaddlePolygon.Root
