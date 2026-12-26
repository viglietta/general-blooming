import FiniteDrawing
import ClosedConclusion

noncomputable section
namespace FiniteDrawing
open SaddleShell
open scoped Classical
open Real
variable {ι : Type} {H : Ports ι} {μ : ℝ} {F : Family H μ} {C : Cuts F}
    {A : Axes F} {W : Docking A C} {D : Data (Cuts.Id F)}
    {m n : Option ι} {p : C.Mark m} {q : C.Mark n} {d : Cuts.Label F m} {e : Cuts.Label F n}

def target (W : Docking A C) (l : Cuts.Id F) (P : Point) : Point :=
  if h : C.Lies P l then W.net h.choose else 0

theorem present (hp : p.on d) : C.Lies p.home ⟨m,d⟩ := ⟨p,hp,rfl⟩

theorem target_mark (W : Docking A C) (hp : p.on d) :
    target W ⟨m,d⟩ p.home = W.net p := by
  have h := present hp
  rw [target,dite_eq_left h]
  apply equal
  have a := W.final_rigid h.choose_spec.1 hp 2
  rw [h.choose.at_one,p.at_one,h.choose_spec.2] at a
  exact a.trans (by simp [Cuts.Mark.home,sqDist])

theorem target_rigid (W : Docking A C) (l : Cuts.Id F) :
    IsRigid (C.polygon l) (target W l) := by
  rcases l with ⟨m,d⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  rw [target_mark W hp,target_mark W hq]
  have h := W.final_rigid hp hq 2
  rw [p.at_one,q.at_one] at h
  exact h

structure Presents (W : Docking A C) (D : Data (Cuts.Id F)) : Prop where
  shape : ∀ l, polygon D l = C.polygon l
  sample : ∀ l, ∀ v ∈ D l, target W l v.1 = v.2

theorem corners {l : Cuts.Id F} (Z : Presents W D) {v : Point × Point} (hv : v ∈ D l) :
    v.1 ∈ C.polygon l := by
  rw [← Z.shape]
  exact subset_convexHull ℝ _ ⟨v,hv,rfl⟩

theorem extract (W : Docking A C)
    (finite : ∀ d, ∃ V : Set Point, V.Finite ∧ C.polygon d = convexHull ℝ V ∧
      ∀ P ∈ V, IsCorner (C.polygon d) P) :
    ∃ D, Presents W D ∧ ∀ d, ∀ v ∈ D d, IsCorner (C.polygon d) v.1 := by
  choose V fv eq sharp using finite
  let f := fun d P => (P,target W d P)
  let D : Data (Cuts.Id F) := fun d => ((fv d).image (f d)).toFinset
  have mem (l) (v) : v ∈ D l ↔ ∃ P ∈ V l, (P,target W l P) = v :=
    Set.Finite.mem_toFinset _
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · intro l
    rw [eq,polygon]
    congr 1
    ext P
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨Q,hq,rfl⟩ := (mem l v).mp hv
      exact hq
    · exact fun h => ⟨_,(mem l _).mpr ⟨P,h,rfl⟩,rfl⟩
  · intro l v hv
    obtain ⟨P,hp,rfl⟩ := (mem l v).mp hv
    rfl
  · intro l v hv
    obtain ⟨P,hp,rfl⟩ := (mem l v).mp hv
    exact sharp l P hp

variable {r : ContactPolicy}

theorem end_on_polygon (Z : Presents W D) (M : Motion D r) (l : Cuts.Id F)
    (P : Point) (hp : P ∈ C.polygon l) : M.send l P 4 = target W l P := by
  have a : IsRigid (polygon D l) (fun Q => M.send l Q 4) :=
    fun _ hq _ hk => M.rigid l _ hq _ hk _ ⟨by norm_num, le_rfl⟩
  have b := target_rigid W l
  rw [← Z.shape] at b hp
  refine unique a b ?_ P hp
  rintro _ ⟨v,hv,rfl⟩
  exact (M.finish l v hv).trans (Z.sample l v hv).symm

end FiniteDrawing
