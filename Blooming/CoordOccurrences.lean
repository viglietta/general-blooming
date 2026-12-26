import CornerJoin
import FiniteDrawingSame

noncomputable section
namespace FiniteDrawing.Occurrence
open SaddleShell
open scoped Classical

abbrev Face (x : Binary.File) := Fin x.length
abbrev Slot (x : Binary.File) (i : Face x) := Fin (x.get i).length

variable (x : Binary.File)
def sample (i : Face x) (j : Slot x i) := Binary.coords ((x.get i).get j)
abbrev State := ∀ i : Face x, Slot x i → Point

def start : State x := fun i j => (sample x i j).1
def finish : State x := fun i j => (sample x i j).2

def Rigid (i : Face x) (y : Slot x i → Point) :=
  ∀ j k, sqDist (y j) (y k) = sqDist (start x i j) (start x i k)

def Lift (i : Face x) (y : Slot x i → Point) (P X : Point) :=
  ∀ j, sqDist X (y j) = sqDist P (start x i j)

def Good (r : ContactPolicy) (s : State x) :=
  (∀ d, Rigid x d (s d)) ∧
  (∀ d e, ∀ P ∈ polygon (Binary.data x) d, P ∈ polygon (Binary.data x) e →
    ∀ Z, Lift x d (finish x d) P Z → Lift x e (finish x e) P Z →
    ∀ X Y, Lift x d (s d) P X → Lift x e (s e) P Y → X = Y) ∧
  (∀ d e, ∀ P ∈ polygon (Binary.data x) d, ∀ Q ∈ polygon (Binary.data x) e,
    ∀ X, Lift x d (s d) P X → Lift x e (s e) Q X → legal (Binary.data x) r d e P Q)

def free (r : ContactPolicy) := {s : State x | Good x r s}

theorem sample_mem (i : Face x) (j : Slot x i) :
    sample x i j ∈ Binary.data x i := by
  simp only [Binary.data,Binary.row,List.mem_toFinset]
  exact List.mem_map_of_mem ((x.get i).get_mem j)

def index (i : Face x) (j : Slot x i) : ↥(Binary.data x i) :=
  ⟨sample x i j,sample_mem x i j⟩

theorem onto (i : Face x) : Function.Surjective (index x i) := by
  rintro ⟨p,hp⟩
  simp only [Binary.data,Binary.row,List.mem_toFinset,List.mem_map] at hp
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
  exact ⟨j,rfl⟩

theorem polygon_eq (i : Face x) :
    polygon (Binary.data x) i = convexHull ℝ (Set.range (start x i)) := by
  unfold polygon
  apply congrArg (convexHull ℝ)
  ext P
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨j,hj⟩ := onto x i ⟨p,hp⟩
    exact ⟨j,congrArg (fun u => u.val.1) hj⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,sample_mem x i j,rfl⟩

def representative (i : Face x) (v : ↥(Binary.data x i)) : Slot x i :=
  (onto x i v).choose

theorem right_inv (i : Face x) (v : ↥(Binary.data x i)) :
    index x i (representative x i v) = v := (onto x i v).choose_spec

def expand (s : Corner.State (Binary.data x)) : State x :=
  fun i j => s i (index x i j)

def collapse (s : State x) : Corner.State (Binary.data x) :=
  fun i j => s i (representative x i j)

theorem expand_cont : Continuous (expand x) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (index x i j)).comp (continuous_apply i)

theorem collapse_cont : Continuous (collapse x) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (representative x i j)).comp (continuous_apply i)

theorem collapse_expand (s : Corner.State (Binary.data x)) :
    collapse x (expand x s) = s := by
  funext i j
  exact congrArg (s i) (right_inv x i j)

theorem rigid_agree {i : Face x} {y : Slot x i → Point} (h : Rigid x i y)
    {j k : Slot x i} (e : start x i j = start x i k) : y j = y k := by
  apply equal
  rw [h j k,e]
  simp [sqDist]

theorem expand_collapse {s : State x} (h : ∀ i, Rigid x i (s i)) :
    expand x (collapse x s) = s := by
  funext i j
  exact rigid_agree x (h i) (congrArg (fun u => u.val.1) (right_inv x i (index x i j)))

theorem rigid_expand (s : Corner.State (Binary.data x)) (i : Face x) :
    Rigid x i (expand x s i) ↔ Corner.Rigid (s i) := by
  constructor
  · intro h j k
    obtain ⟨a,rfl⟩ := onto x i j
    obtain ⟨b,rfl⟩ := onto x i k
    exact h a b
  exact fun h j k => h (index x i j) (index x i k)

theorem lift_expand (s : Corner.State (Binary.data x)) (i : Face x) (P X : Point) :
    Lift x i (expand x s i) P X ↔ Corner.Lift (s i) P X := by
  constructor
  · intro h j
    obtain ⟨a,rfl⟩ := onto x i j
    exact h a
  exact fun h j => h (index x i j)

theorem expand_start : expand x (Corner.start (Binary.data x)) = start x := rfl
theorem expand_finish : expand x (Corner.finish (Binary.data x)) = finish x := rfl

theorem good_expand (r : ContactPolicy) (s : Corner.State (Binary.data x)) :
    Good x r (expand x s) ↔ Corner.Good (Binary.data x) r s := by
  unfold Good Corner.Good
  rw [← expand_finish]
  simp only [rigid_expand,lift_expand]

theorem good_collapse (r : ContactPolicy) {s : State x} (h : Good x r s) :
    Corner.Good (Binary.data x) r (collapse x s) := by
  rw [← good_expand,expand_collapse x h.1]
  exact h

def equivalence (r : ContactPolicy) :
    Corner.free (Binary.data x) r ≃ₜ free x r where
  toFun s := ⟨expand x s.val,(good_expand x r s.val).mpr s.property⟩
  invFun s := ⟨collapse x s.val,good_collapse x r s.property⟩
  left_inv s := Subtype.ext (collapse_expand x s.val)
  right_inv s := Subtype.ext (expand_collapse x s.property.1)
  continuous_toFun := ((expand_cont x).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((collapse_cont x).comp continuous_subtypeVal).subtype_mk _

theorem joined_iff (r : ContactPolicy) (s t : Corner.State (Binary.data x)) :
    JoinedIn (free x r) (expand x s) (expand x t) ↔
      JoinedIn (Corner.free (Binary.data x) r) s t := by
  constructor
  · intro p
    have a := p.map (collapse_cont x).continuousOn
    rw [collapse_expand,collapse_expand] at a
    apply a.mono
    rintro _ ⟨u,hu,rfl⟩
    exact good_collapse x r hu
  · intro p
    apply (p.map (expand_cont x).continuousOn).mono
    rintro _ ⟨u,hu,rfl⟩
    exact (good_expand x r u).mpr hu

theorem corner_iff (r : ContactPolicy) :
    JoinedIn (free x r) (start x) (finish x) ↔
      JoinedIn (Corner.free (Binary.data x) r)
        (Corner.start (Binary.data x)) (Corner.finish (Binary.data x)) :=
  joined_iff x r (Corner.start (Binary.data x)) (Corner.finish (Binary.data x))

theorem join_iff (r : ContactPolicy) :
    JoinedIn (free x r) (start x) (finish x) ↔ Nonempty (Motion (Binary.data x) r) :=
  (corner_iff x r).trans (Corner.join_iff _ _)

theorem file_iff (r : ContactPolicy) :
    JoinedIn (free x r) (start x) (finish x) ↔ Binary.language r (Binary.code x) :=
  (join_iff x r).trans (Binary.exact_file r x).symm

#print axioms equivalence
#print axioms join_iff
#print axioms file_iff
end FiniteDrawing.Occurrence
