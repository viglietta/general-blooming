import CoordOccurrencesStrict

noncomputable section
namespace FiniteDrawing.Occurrence
open SaddleShell

variable (x : Binary.File)

def Tracks (r : ContactPolicy) (f : ℝ → State x) : Prop :=
  Continuous f ∧ f 0 = start x ∧ f 4 = finish x ∧ ∀ t ∈ Corner.Time, Good x r (f t)

def Follows {r : ContactPolicy} (M : Motion (Binary.data x) r) (f : ℝ → State x) : Prop :=
  ∀ t ∈ Corner.Time, ∀ i j, M.send i (start x i j) t = f t i j

def toCornerPath {r : ContactPolicy} {f : ℝ → State x} (h : Tracks x r f) :
    Corner.Path (Binary.data x) r where
  pos t := collapse x (f t)
  cont d j := (continuous_apply j).comp ((continuous_apply d).comp ((collapse_cont x).comp h.1))
  begins := by rw [h.2.1,← expand_start,collapse_expand]
  ends := by rw [h.2.2.1,← expand_finish,collapse_expand]
  good t ht := good_collapse x r (h.2.2.2 t ht)

theorem follows {r : ContactPolicy} {f : ℝ → State x} (h : Tracks x r f) :
    Follows x (toCornerPath x h).motion f := by
  let L := toCornerPath x h
  intro t ht i j
  have a := L.lift (Corner.vertex (index x i j)) ht (index x i j)
  have e : L.pos t i (index x i j) = f t i j :=
    congrFun (congrFun (expand_collapse x (h.2.2.2 t ht).1) i) j
  apply equal
  rw [← e]
  exact a.trans (by simp [sqDist])

theorem sampled {r : ContactPolicy} {f : ℝ → State x} {M : Motion (Binary.data x) r}
    (p : Follows x M f) (t : ℝ) (ht : t ∈ Corner.Time) :
    f t = expand x ((Corner.path M).pos t) := by
  funext i j
  exact (p t ht i j).symm

theorem tracks_iff (r : ContactPolicy) (f : ℝ → State x) :
    Tracks x r f ↔ Continuous f ∧ ∃ M : Motion (Binary.data x) r, Follows x M f := by
  constructor
  · exact fun h => ⟨h.1,(toCornerPath x h).motion,follows x h⟩
  · rintro ⟨c,M,p⟩
    refine ⟨c,?_,?_,?_⟩
    · rw [sampled x p 0 ⟨le_rfl,by norm_num⟩,(Corner.path M).begins,expand_start]
    · rw [sampled x p 4 ⟨by norm_num,le_rfl⟩,(Corner.path M).ends,expand_finish]
    · intro t ht
      rw [sampled x p t ht,good_expand]
      exact (Corner.path M).good t ht

theorem strict_tracks_iff (r : ContactPolicy) (f : ℝ → State x) :
    (Tracks x r f ∧ ∀ t ∈ Corner.Time, 0 < t → Exact x (f t)) ↔
      Continuous f ∧ ∃ M : Motion (Binary.data x) r, Follows x M f ∧ M.Strict := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h.1,(toCornerPath x h).motion,follows x h,(toCornerPath x h).strict ?_⟩
    intro t ht pos
    change Corner.Exact (Binary.data x) (collapse x (f t))
    rw [← exact_expand,expand_collapse x (h.2.2.2 t ht).1]
    exact k t ht pos
  · rintro ⟨c,M,p,k⟩
    refine ⟨(tracks_iff x r f).mpr ⟨c,M,p⟩,?_⟩
    intro t ht pos
    rw [sampled x p t ht,exact_expand]
    exact Corner.exact_sample M k ht pos

theorem incompatible (r : ContactPolicy) {i : Face x} {j k : Slot x i}
    (h : start x i j = start x i k) (g : finish x i j ≠ finish x i k) :
    ¬ Binary.language r (Binary.code x) := by
  intro a
  have q := (file_iff x r).mpr a
  exact g (rigid_agree x (q.target_mem.1 i) h)

theorem word_iff (r : ContactPolicy) (w : Complexity.Word) :
    Binary.language r w ↔ ∃ y : Binary.File,
      Binary.code y = w ∧ JoinedIn (free y r) (start y) (finish y) := by
  simp only [Binary.language,join_iff]

#print axioms tracks_iff
#print axioms strict_tracks_iff
#print axioms incompatible
#print axioms word_iff
end FiniteDrawing.Occurrence
