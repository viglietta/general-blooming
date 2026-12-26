import GridIndexedArm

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

def middle : Bool → Piece I
  | false => .inr (.inl (Clear.Order.Layout.spine .left _))
  | true => .inr (.inr (Clear.Order.Layout.spine .right _))

def cap (g : Points I) (K : ℕ) (n m : V) (b : Bool) : Stamp I :=
  let s := (hub I).port g K n m false b
  let t := (hub I).port g K n m true b
  ⟨skeleton I g K n m,fun x => if x = lowID I then s.ac else if x = highID I then t.ac else s.bd,
    fun c => if c then s.cd else s.ab⟩

theorem middle_labels (b : Bool) : corners I (middle I b) =
    {lowID I,highID I,if b then eastID I else westID I} := by
  cases b
  · exact left_labels I
  exact right_labels I

theorem middle_marked (b : Bool) (i : Identifier I) (x : i ∈ corners I (middle I b)) :
    marked I i := by
  refine ⟨b,?_⟩
  cases b <;> exact x

theorem cap_good (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) (b : Bool) :
    Good I g h (middle I b) (cap I g K n m b) := by
  let u := (hub I).rear g K n
  have ok := (Hub.build q (hub_proper I) s.west.1 lim).valid
  let S := skeleton I g K n m
  let y := if b then eastID I else westID I
  have y₁ : y ≠ lowID I ∧ y ≠ highID I := by
    obtain ⟨_,l,r,a,c,_⟩ := cardinal I
    cases b
    · exact ⟨a,l⟩
    exact ⟨c,r⟩
  have e : corners I (middle I b) = {lowID I,highID I,y} := middle_labels I b
  have sa (i) (w : i ∈ ({lowID I,highID I,y} : Set _)) (c : Bool) :
      S (c,i) = pack I g u (c,i) :=
    unchanged_marked I _ _ _ _ _ (middle_marked I b _ (e.symm ▸ w)) _
  obtain ⟨a,d,x,w,c,t,l,r⟩ := reading I g u
  have fa := (sa _ (.inl rfl) false).trans a
  have fb := (sa _ (.inr (.inl rfl)) false).trans d
  have fc := (sa _ (.inl rfl) true).trans c
  have fd := (sa _ (.inr (.inl rfl)) true).trans t
  have fx := sa y (.inr (.inr rfl)) false
  have fy := sa y (.inr (.inr rfl)) true
  refine ⟨skeleton_close I q s lim,?_,?_,fun ne => (ne (by
    cases b <;> simp [middle,depth,localDepth,Clear.Order.Layout.spine])).elim⟩
  · change ∀ i ∈ corners I (middle I b), Seed (S (false,i)) (S (true,i)) ((cap I g K n m b).pin i)
    rw [e]
    rintro i (rfl|rfl|rfl)
    · rw [fa,fc]
      simp only [cap,ite_true]
      exact ok.left
    · rw [fb,fd]
      simp only [cap,(cardinal I).1.symm,ite_true,ite_false]
      exact ok.right
    rw [fx,fy]
    simp only [cap,ite_eq_right y₁.1,ite_eq_right y₁.2]
    unfold y
    cases b
    · simp only [Bool.false_eq_true,ite_false,x,l]
      exact ok.xy
    simp only [ite_true,w,r]
    exact ok.wz
  change ∀ j i, i ∈ corners I (middle I b) → ∀ i' ∈ corners I (middle I b),
    Seed (S (j,i)) (S (j,i')) ((cap I g K n m b).plane j)
  rw [e]
  intro j
  apply fixed_plane (P:=fun i => S (j,i))
  cases j
  · rw [fa,fb,fx]
    unfold y
    cases b
    · simp only [Bool.false_eq_true,ite_false,x]
      exact s.west
    simp only [ite_true,w]
    exact s.east
  rw [fc,fd,fy]
  unfold y
  cases b
  · simp only [Bool.false_eq_true,ite_false,l]
    exact ok.first
  simp only [ite_true,r]
  exact ok.second

def seed (g : Points I) (K : ℕ) (n m : V) : Piece I → Stamp I
  | .inr (.inl (.wing j)) => arm I (skeleton I g K n m) (wingPanel I g K n m false j)
  | .inr (.inr (.wing j)) => arm I (skeleton I g K n m) (wingPanel I g K n m true j)
  | .inr (.inr _) => cap I g K n m true
  | _ => cap I g K n m false

theorem seed_points (g : Points I) (K : ℕ) (n m : V) (t : Piece I) :
    (seed I g K n m t).P = skeleton I g K n m := by
  rcases t with _|(i|j)
  · rfl
  · cases i <;> rfl
  cases j <;> rfl

theorem seed_good (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) {t : Piece I} (d : depth I t = 0) :
    Good I g h t (seed I g K n m t) := by
  rcases t with (⟨i,j⟩|⟨i,j⟩)|(i|j)
  · simp [depth] at d
  · simp [depth] at d
  · cases i with
    | cap i lo hi =>
      have eq : i = Clear.Order.Layout.upper .left (Fintype.card (A I)) := by
        simp only [depth,localDepth] at d; omega
      subst i
      exact cap_good I q s lim false
    | wing j => exact arm_good I q s lim false j
    | _ => simp [depth,localDepth] at d
  cases j with
  | cap i lo hi =>
    have eq : i = Clear.Order.Layout.upper .right (count I true) := by
      rw [count]; simp only [depth,localDepth] at d; omega
    subst i
    exact cap_good I q s lim true
  | wing j => exact arm_good I q s lim true j
  | _ => simp [depth,localDepth] at d

#print axioms seed_good
end Short
end TriangleTree.Book.Jacket.Repaired
end
