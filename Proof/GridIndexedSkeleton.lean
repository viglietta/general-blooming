import GridIndexedAssign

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
open SaddleMount.TrianglePair.Wing.Zig (Panel)
variable {g : Points I} {f : Site I → R} {K e h B p : ℕ} {n m : V}

theorem at_port (g : Points I) (K : ℕ) (n m : V) (b : Bool) :
    Placed ((hub I).port g K n m b b) (rail I b false (count I b)) (rail I b false 0)
      (rail I b true (count I b)) (rail I b true 0) (skeleton I g K n m) := by
  obtain ⟨aa,bb,xx,ww,cc,dd,yy,zz⟩ := reading I g ((hub I).rear g K n)
  rw [Placed,unchanged_end I _ _ _ _ (.inr rfl),unchanged_end I _ _ _ _ (.inl rfl),
    unchanged_end I _ _ _ _ (.inr rfl),unchanged_end I _ _ _ _ (.inl rfl),
    (rail_ends I b false).1,(rail_ends I b false).2,(rail_ends I b true).1,(rail_ends I b true).2]
  cases b
  · exact ⟨aa.symm,xx.symm,cc.symm,yy.symm⟩
  exact ⟨bb.symm,ww.symm,dd.symm,zz.symm⟩

theorem prepared (g : Points I) (K : ℕ) (n m : V) (b : Bool) :
    Wing.Zig.Start ((hub I).port g K n m b b) (skeleton I g K n m) (paths I b) := by
  intro w ws eq
  obtain ⟨a,c,d,z⟩ := Wing.Zig.first (r:=rail I b) (n:=count I b) eq
  rw [a,c,d,z]
  exact at_port I g K n m b

theorem panels_ok (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) (b : Bool) (t : Panel (Site I)) (j : t ∈ panels I g K n m b) :
    t.Good g h ∧ t.Installed (skeleton I g K n m) := by
  have a := (long_paths I q s lim b).2
  exact ⟨Wing.Zig.good a _ j,Wing.Zig.install a (prepared I g K n m b)
    (Wing.Zig.valid (unique_rail I b)) (merge_points I g K n m b) _ j⟩

theorem ready_eight (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) : Ready I (skeleton I g K n m) g h := by
  have t := hub_ready I q s lim
  refine ⟨fun b => Record.transport I (t.covers b)
    (fun x y => unchanged_marked I _ _ _ _ x ⟨b,y⟩),?_⟩
  intro x d b
  rw [unchanged_marked I _ _ _ _ x d b]
  exact (t.accuracy x d b).trans (Quant.step2_down (by unfold Wing.Zig.budget Wing.launchBits; omega))

theorem eight_close (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) : Close I (eight I g K n) g h := by
  rintro ⟨c,x⟩
  have t := hub_ready I q s lim
  by_cases y : marked I x
  · exact (t.accuracy x y c).trans (Quant.step2_down (by unfold Wing.Zig.budget Wing.launchBits; omega))
  have a : x ≠ lowID I := by rintro rfl; exact y ⟨false,by rw [left_labels]; exact .inl rfl⟩
  have b : x ≠ highID I := by rintro rfl; exact y ⟨false,by rw [left_labels]; exact .inr (.inl rfl)⟩
  have d : x ≠ westID I := by rintro rfl; exact y ⟨false,by rw [left_labels]; exact .inr (.inr rfl)⟩
  have u : x ≠ eastID I := by rintro rfl; exact y ⟨true,by rw [right_labels]; exact .inr (.inr rfl)⟩
  simp [eight,pack,a,b,d,u,err,len,inner]
  positivity

theorem skeleton_close (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) : Close I (skeleton I g K n m) g h := by
  have all (b : Bool) (x) (u : x ∈ changes I g K n m b) :
      err (lift x.2) (lift (g x.1)) ≤ step h ^ 2 := by
    obtain ⟨t,ht,j⟩ := List.mem_flatMap.mp u
    have a := (panels_ok I q s lim b t ht).1.next
    simp only [Panel.points,List.mem_cons,List.not_mem_nil,or_false] at j
    rcases j with rfl|rfl
    · exact a.1
    exact a.2.2.1
  intro i
  rcases assign_mem (g:=eight I g K n) (ps:=merged I g K n m) i with x|x
  · rw [skeleton,x]
    exact eight_close I q s lim _
  change (i,skeleton I g K n m i) ∈ changes I g K n m false ++ changes I g K n m true at x
  rcases List.mem_append.mp x with l|r
  · exact all false (i,skeleton I g K n m i) l
  exact all true (i,skeleton I g K n m i) r

theorem skeleton_general (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) (a : Grid.stableBits B p ≤ h) :
    General (lift ∘ skeleton I g K n m) := by
  exact q.general (fun i => (Grid.max_error (step_pos _).le (skeleton_close I q s lim i)).trans
    (Quant.step_down a))

#print axioms panels_ok
#print axioms skeleton_general
end TriangleTree.Book.Jacket.Repaired
end
