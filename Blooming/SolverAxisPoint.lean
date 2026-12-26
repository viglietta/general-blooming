import SolverAxisSample
import SolverSweepTrack

namespace Bridge.Workspace.AxisPoint
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero
open Set Sweep SectionTerms Param
open Emit (ones)

def size (n : ℕ) (P h : Term) := (4 * budget n P h + 1)^n
def sharp (n : ℕ) (P h : Term) := (2 * budget n P h + 1)^n

variable {X : Type} {s : X → Word}

theorem power_space {n : X → ℕ} {P h : X → Term} (c : ℕ)
    (hn : Space s (fun x => ones (n x))) (hp : Space s (fun x => (P x).toData.toBits))
    (hh : Space s (fun x => (h x).toData.toBits)) :
    Short s (fun x => (c * budget (n x) (P x) (h x) + 1) ^ n x) := by
  have length : Short s (fun x => (sliceTerm (n x) (P x) (h x)).toData.size) :=
    (Short.wordLength (slice_space hn hp hh)).change fun _ => LeanCanny.Data.length_toBits _
  exact ((Short.const s c).mul (length.add (Short.const s 2))).succ.radixPow hn

theorem size_space {n : X → ℕ} {P h : X → Term}
    (hn : Space s (fun x => ones (n x))) (hp : Space s (fun x => (P x).toData.toBits))
    (hh : Space s (fun x => (h x).toData.toBits)) :
    Short s (fun x => size (n x) (P x) (h x)) :=
  power_space 4 hn hp hh

theorem sharp_space {n : X → ℕ} {P h : X → Term}
    (hn : Space s (fun x => ones (n x))) (hp : Space s (fun x => (P x).toData.toBits))
    (hh : Space s (fun x => (h x).toData.toBits)) :
    Short s (fun x => sharp (n x) (P x) (h x)) :=
  power_space 2 hn hp hh

variable {B n : ℕ} {P h : Term} {v : ℝ}

theorem sharp_samples (n : ℕ) (P h : Term) (v : ℝ) :
    ∃ T : Set (Fin n → ℝ), T.Finite ∧ T.ncard ≤ sharp n P h ∧
      T ⊆ fiber (locus n P) (onVector n h) v ∧
      ∀ x ∈ fiber (locus n P) (onVector n h) v, ∃ y ∈ T,
        JoinedIn (fiber (locus n P) (onVector n h) v) y x := by
  have d := slice_degree n P h v
  obtain ⟨g,hg,eq⟩ := uniform_critical d
  have sample := candidate_cover d
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (f:=g) (fun i => (hg i).raise (by omega)) (fun p hp => ⟨hp.1,eq p hp⟩)
  simp only [Fintype.card_fin] at sample
  rw [← slice_zero]
  exact ⟨_,sample⟩

theorem samples (n : ℕ) (P h : Term) (v : ℝ) :
    ∃ T : Set (Fin n → ℝ), T.Finite ∧ T.ncard ≤ size n P h ∧
      T ⊆ fiber (locus n P) (onVector n h) v ∧
      ∀ x ∈ fiber (locus n P) (onVector n h) v, ∃ y ∈ T,
        JoinedIn (fiber (locus n P) (onVector n h) v) y x := by
  simpa only [Fintype.card_fin,size,slice_zero] using improved_bound (slice_degree n P h v)

theorem labels {Y : Type} {T : Set Y} (fin : T.Finite) (le : T.ncard ≤ B) :
    ∃ used : Set (Fin B), Nonempty (used ≃ T) := by
  classical
  let := fin.fintype
  rw [← Set.fintypeCard_eq_ncard] at le
  let f := fun t : T => Fin.castLE le (Fintype.equivFin T t)
  have inj : Function.Injective f := fun _ _ e =>
    (Fintype.equivFin T).injective (Fin.ext (congrArg (Fin.val (n:=B)) e))
  exact ⟨Set.range f,⟨(Equiv.ofInjective f inj).symm⟩⟩

theorem points {Y : Type} [MetricSpace Y] {S : Set Y}
    (cov : ∃ T : Set Y, T.Finite ∧ T.ncard ≤ B ∧ T ⊆ S ∧
      ∀ x ∈ S, ∃ y ∈ T, JoinedIn S y x) :
    ∃ used : Set (Fin B), ∃ z : used → Y, Function.Injective z ∧
      (∀ i, z i ∈ S) ∧ ∀ x ∈ S, ∃ i, JoinedIn S (z i) x := by
  obtain ⟨T,fin,le,sub,hit⟩ := cov
  obtain ⟨used,⟨e⟩⟩ := labels fin le
  refine ⟨used,fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => sub (e i).property,?_⟩
  intro x hx
  obtain ⟨y,hy,p⟩ := hit x hx
  exact ⟨e.symm ⟨y,hy⟩,by simpa using p⟩

theorem tracks_of {Y : Type} [MetricSpace Y] {K : Set Y} {t : Y → ℝ}
    (cov : ∃ T : Set Y, T.Finite ∧ T.ncard ≤ B ∧ T ⊆ fiber K t v ∧
      ∀ x ∈ fiber K t v, ∃ y ∈ T, JoinedIn (fiber K t v) y x) :
    ∃ used : Set (Fin B), ∃ u : used → Track K t,
      (∀ i, (u i).lo = v ∧ (u i).hi = v) ∧
      ∀ x ∈ fiber K t v, ∃ i, x ∈ (u i).piece ∧ JoinedIn (fiber K t v) ((u i).σ v) x := by
  obtain ⟨used,z,_,mem,hit⟩ := points cov
  refine ⟨used,fun i => Track.single t (mem i).1,
    fun i => ⟨(mem i).2,(mem i).2⟩,?_⟩
  intro x hx
  obtain ⟨i,join⟩ := hit x hx
  refine ⟨i,Track.single_cover _ ?_,join⟩
  rw [(mem i).2]
  have c := (isPathConnected_pathComponentIn join.source_mem).isConnected.isPreconnected
  exact c.subset_connectedComponentIn (mem_pathComponentIn_self join.source_mem)
    (fun _ hy => hy.target_mem) join

theorem tracks (n : ℕ) (P h : Term) (v : ℝ) :
    ∃ used : Set (Fin (size n P h)),
    ∃ u : used → Track (locus n P) (onVector n h),
      (∀ i, (u i).lo = v ∧ (u i).hi = v) ∧
      ∀ x ∈ fiber (locus n P) (onVector n h) v, ∃ i,
        x ∈ (u i).piece ∧ JoinedIn (fiber (locus n P) (onVector n h) v) ((u i).σ v) x :=
  tracks_of (samples n P h v)

theorem sharp_tracks (n : ℕ) (P h : Term) (v : ℝ) :
    ∃ used : Set (Fin (sharp n P h)),
    ∃ u : used → Track (locus n P) (onVector n h),
      (∀ i, (u i).lo = v ∧ (u i).hi = v) ∧
      ∀ x ∈ fiber (locus n P) (onVector n h) v, ∃ i,
        x ∈ (u i).piece ∧ JoinedIn (fiber (locus n P) (onVector n h) v) ((u i).σ v) x :=
  tracks_of (sharp_samples n P h v)

theorem trackOptions (n : ℕ) (P h : Term) :
    ∃ f : ℝ → Fin (sharp n P h) → Option (Track (locus n P) (onVector n h)),
      (∀ v i u, f v i = some u → u.lo = v ∧ u.hi = v) ∧
      ∀ v, ∀ x ∈ fiber (locus n P) (onVector n h) v, ∃ i u,
        f v i = some u ∧ x ∈ u.piece ∧
        JoinedIn (fiber (locus n P) (onVector n h) v) (u.σ v) x := by
  classical
  choose used u level hit using sharp_tracks n P h
  refine ⟨fun v i => if a : i ∈ used v then some (u v ⟨i,a⟩) else none,?_,?_⟩
  · intro v i t eq
    dsimp only at eq
    split at eq
    · cases eq
      exact level _ _
    · contradiction
  · intro v x hx
    obtain ⟨i,inside,path⟩ := hit v x hx
    exact ⟨i.val,u v i,by simp [i.property],inside,path⟩

#print axioms tracks
#print axioms trackOptions
#print axioms sharp_space

end Bridge.Workspace.AxisPoint
