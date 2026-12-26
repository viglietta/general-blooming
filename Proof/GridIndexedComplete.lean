import GridIndexedNormals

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

variable {tasks : List (Piece I)}

def plate (g : Points I) (K : ℕ) (n m : V) (i : Tag I) (b : Bool) :=
  (result I g K n m (piece I i)).plane b

def normal (g : Points I) (K : ℕ) (n m : V) : Skin I → V
  | .inl (.inl (.inl i)) => plate I g K n m i false
  | .inl (.inl (.inr j)) => wallNormal I g K n m none j
  | .inl (.inr i) => plate I g K n m i true
  | .inr ⟨p,j⟩ => wallNormal I g K n m (some p) j

theorem incident (p : Wall I) (j : Fin 2) (i : Site I) (y : i ∈ range (sewn I (wall I p j))) :
    i.2 ∈ corners I (owner I p) := by
  have a : older I p ∈ corners I (owner I p) := (old_new I p).2.2.2.1
  have b : pick I (owner I p) ∈ corners I (owner I p) := by
    rw [corners,(card I _).2.2.2]
    exact .inr (.inr rfl)
  rcases assigned I p j with u|u <;> rw [u] at y <;> rcases y with rfl|rfl|rfl
  all_goals first | exact a | exact b

theorem correct (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : allowance I B p h ≤ K) (all : ∀ t, t ∈ tasks) (w : Skin I) :
    Flat I (output I g K n m tasks) (normal I g K n m w) (range (sewn I w)) := by
  have endcap (i : Tag I) (b : Bool) :
      Flat I (output I g K n m tasks) (plate I g K n m i b)
        (range (sewn I (if b then Rim.bottom i else Rim.top i))) := by
    rw [cover_face]
    have z : corners I (piece I i) = ids I i := by
      rw [corners,show tag I (piece I i) = i from (numbering I).left_inv i]
    rintro _ ⟨x,e,rfl⟩ _ ⟨y,d,rfl⟩
    rw [← z] at e d
    rw [written I _ _ _ _ (all (piece I i)) (b,x) e,written I _ _ _ _ (all (piece I i)) (b,y) d]
    exact (final_good I q s lim _).plates b _ e _ d
  have strip (v : Wall I) (j : Fin 2) :
      Flat I (output I g K n m tasks) (wallNormal I g K n m v j)
        (range (sewn I (wall I v j))) := by
    intro i a l d
    rw [written I _ _ _ _ (all _) i (incident I v j i a),
      written I _ _ _ _ (all _) l (incident I v j l d)]
    exact wall_stamped I q s lim v j i a l d
  rcases w with ((i|j)|i)|⟨v,j⟩
  · exact endcap i false
  · exact strip none j
  · exact endcap i true
  exact strip (some v) j

theorem explicit_rows (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : allowance I B p h ≤ K) (all : ∀ t, t ∈ tasks) (w : Skin I) :
    (indexed I (output I g K n m tasks) w (normal I g K n m w)).Valid
      (output I g K n m tasks) := by
  have u := correct I q s lim all w
  exact ⟨rfl,rfl,rfl,u _ (mem_range_self Corner.apex) _ (mem_range_self Corner.lo),
      u _ (mem_range_self Corner.apex) _ (mem_range_self Corner.hi)⟩

theorem fixed (g : Points I) (K : ℕ) (n m : V) (all : ∀ t, t ∈ tasks)
    (i : Identifier I) (y : marked I i) : output I g K n m tasks (false,i) = g (false,i) := by
  obtain ⟨b,z⟩ := y
  have v : i ∈ corners I (middle I b) := by cases b <;> exact z
  have e : depth I (middle I b) = 0 := by cases b <;> simp [depth,middle,localDepth,Clear.Order.Layout.spine]
  rw [written I g K n m (all (middle I b)) (false,i) v,at_root I _ _ _ _ e,seed_points,
    unchanged_marked I _ _ _ _ i ⟨b,z⟩,eight_front]

def accuracy (h B p : ℕ) := h+1+Grid.stableBits B p

theorem complete (q : Grid.Robust (h+1) B p f g) (s : Stance I g n m)
    (lim : allowance I B p (accuracy h B p) ≤ K) (all : ∀ t, t ∈ tasks) :
    let Q := output I g K n m tasks
    let N := normal I g K n m
    (∀ w, (indexed I Q w (N w)).Valid Q) ∧ General (lift ∘ Q) ∧
      (∀ i, dist (lift (Q i)) (f i) < step h) ∧
      (∀ i, marked I i → Q (false,i) = g (false,i)) ∧ FileFor (roster I Q N) Q := by
  intro Q N
  have z (i) : dist (lift (Q i)) (lift (g i)) ≤ step (accuracy h B p) :=
    Grid.max_error (step_pos _).le (output_close I q s lim tasks i)
  have gen : General (lift ∘ Q) := q.general
    (fun i => (z i).trans (Quant.step_down (by unfold accuracy; omega)))
  have rows := explicit_rows I q s lim all
  refine ⟨rows,gen,?_,fixed I _ _ _ _ all,file_for ?_ (scaled I gen)⟩
  · intro i
    have a := (z i).trans (Quant.step_down (show h+1 ≤ accuracy h B p by unfold accuracy; omega))
    have e := add_lt_add_of_le_of_lt a (q.close i)
    rw [Grid.half_step] at e
    linarith only [e,dist_triangle (lift (Q i)) (lift (g i)) (f i)]
  intro t u
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp u
  exact rows w

#print axioms complete
end Short
end TriangleTree.Book.Jacket.Repaired
end
