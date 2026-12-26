import GridIndexedResolve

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

def rank (t : Piece I) := (half I).rank (tag I t)

theorem ascend {t u : Piece I} (ne : t ≠ u) (r : rank I u ≤ rank I t)
    {x : Identifier I} (a : x ∈ corners I t) (b : x ∈ corners I u) :
    rank I (prev I t) < rank I t ∧ x ∈ corners I (prev I t) ∧
    ∀ c, (result I g K n m t).P (c,x) = (result I g K n m (prev I t)).P (c,x) := by
  have e : tag I u ≠ tag I t := fun h => ne ((numbering I).symm.injective h).symm
  have nr : tag I t ≠ (half I).root := by
    intro h
    have v := (half I).drops _ (e.trans_eq h)
    rw [rank,rank,h,(half I).small] at r
    omega
  have y : x ≠ (half I).tip (tag I t) := by
    intro h
    exact (half I).fresh _ nr _ e r (h ▸ b)
  rw [rank,prev_tag,corners,prev_tag]
  exact ⟨(half I).drops _ nr,(half I).old _ nr _ a y,copy I _ _ _ _ t nr x y⟩

theorem agree (g : Points I) (K : ℕ) (n m : V) (t u : Piece I)
    {x : Identifier I} (a : x ∈ corners I t) (b : x ∈ corners I u) (c : Bool) :
    (result I g K n m t).P (c,x) = (result I g K n m u).P (c,x) := by
  by_cases ne : t = u
  · rw [ne]
  rcases le_total (rank I u) (rank I t) with l|l
  · obtain ⟨r,y,h⟩ := ascend I (g:=g) (K:=K) (n:=n) (m:=m) ne l a b
    exact (h c).trans (agree g K n m _ u y b c)
  obtain ⟨r,y,h⟩ := ascend I (g:=g) (K:=K) (n:=n) (m:=m) (Ne.symm ne) l b a
  exact (agree g K n m t _ a y c).trans (h c).symm
termination_by rank I t + rank I u
decreasing_by all_goals omega

def labels (t : Piece I) := [firstID I t,secondID I t,pick I t]

theorem label_iff {t : Piece I} {x : Identifier I} :
    x ∈ labels I t ↔ x ∈ corners I t := by
  simp [labels,corners,(card I t).2.2.2]

def sites (t : Piece I) := (labels I t).flatMap fun i => [(false,i),(true,i)]

theorem sites_iff {t : Piece I} {i : Site I} :
    i ∈ sites I t ↔ i.2 ∈ corners I t := by
  rcases i with ⟨(_|_),x⟩ <;> simp [sites,label_iff]

def writes (g : Points I) (K : ℕ) (n m : V) (t : Piece I) :=
  (sites I t).map fun i => (i,(result I g K n m t).P i)

def output (g : Points I) (K : ℕ) (n m : V) (tasks : List (Piece I)) :=
  assign g (tasks.flatMap (writes I g K n m))

theorem written (g : Points I) (K : ℕ) (n m : V) {tasks : List (Piece I)} {t : Piece I}
    (a : t ∈ tasks) (i : Site I) (u : i.2 ∈ corners I t) :
    output I g K n m tasks i = (result I g K n m t).P i := by
  let z := (result I g K n m t).P i
  let entries := tasks.flatMap (writes I g K n m)
  have v : (i,z) ∈ entries :=
    List.mem_flatMap.mpr ⟨t,a,List.mem_map.mpr ⟨i,(sites_iff I).mpr u,rfl⟩⟩
  have eq : ∀ y, (i,y) ∈ entries → y = z := by
    intro y m'
    obtain ⟨w,_,r⟩ := List.mem_flatMap.mp m'
    obtain ⟨j,h,e⟩ := List.mem_map.mp r
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact agree I g K n m w t ((sites_iff I).mp h) u _
  suffices ∀ l : List (Site I × V), (i,z) ∈ l → (∀ y, (i,y) ∈ l → y = z) →
      assign g l i = z from this _ v eq
  intro l p q
  induction l with
  | nil => cases p
  | cons x xs ih =>
    obtain ⟨j,y⟩ := x
    rw [assign]
    split
    next h =>
      subst j
      exact q y (List.mem_cons_self ..)
    next h =>
      apply ih _ (fun v a => q v (List.mem_cons_of_mem _ a))
      exact (List.mem_cons.mp p).resolve_left (fun e => h (Prod.mk.inj e).1)

theorem output_close (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : allowance I B p h ≤ K) (tasks : List (Piece I)) :
    Close I (output I g K n m tasks) g h := by
  intro i
  unfold output
  rcases assign_mem (g:=g) (ps:=tasks.flatMap (writes I g K n m)) i with x|x
  · rw [x]
    simp [err,len,inner]
    positivity
  obtain ⟨t,_,j⟩ := List.mem_flatMap.mp x
  obtain ⟨z,_,u⟩ := List.mem_map.mp j
  have y := (Prod.mk.inj u).1
  have w := (Prod.mk.inj u).2
  rw [y] at w
  rw [← w]
  exact (final_good I q s lim t).close i

#print axioms written
#print axioms output_close
end Short
end TriangleTree.Book.Jacket.Repaired
end
