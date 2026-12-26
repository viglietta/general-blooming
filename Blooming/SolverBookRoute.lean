import SolverBookStage
import DividerPoseSafeAngle

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

open Real
open FreeNet.Distributed.Twelve.Front (dial five)
open FreeNet.Distributed.Twelve.Scheme.Route (early late early_cont late_cont order)

theorem path (yes : I.canReverse) :
    JoinedIn {q | Stage S T q} (dial r (home I)) (finish S T) := by
  have h : JoinedIn {q | Stage S T q} (dial r (home I)) (fun _ => five r) := by
    obtain ⟨p,b⟩ := clear_path yes
    exact ⟨⟨⟨fun t => dial r (p t),Front.continuous_dial.comp p.continuous⟩,
      by simp,by simp [Front.released]⟩,fun t => .inl ⟨p t,b t,rfl⟩⟩
  exact h.trans ((release_path S T).mono (fun _ z => .inr z))

structure Route where
  K : Set (Blade I → ℝ)
  compact : IsCompact K
  stage : ∀ q ∈ K, Stage S T q
  start : dial r (home I) ∈ K
  stop : finish S T ∈ K
  travel : I.canReverse → JoinedIn K (dial r (home I)) (finish S T)

theorem compact_route : Nonempty (Route S T) := by
  by_cases yes : I.canReverse
  · obtain ⟨p,h⟩ := path S T yes
    refine ⟨⟨Set.range p,isCompact_range p.continuous,?_,⟨0,p.source⟩,⟨1,p.target⟩,
      fun _ => ⟨p,fun t => ⟨t,rfl⟩⟩⟩⟩
    rintro _ ⟨t,rfl⟩
    exact h t
  refine ⟨⟨{dial r (home I),finish S T},isCompact_singleton.insert _,?_,by simp,by simp,
    fun e => (yes e).elim⟩⟩
  rintro _ (rfl|e)
  · exact .inl ⟨_,Front.home_clear I,rfl⟩
  rw [Set.mem_singleton_iff] at e
  rw [e]
  obtain ⟨p,h⟩ := release_path S T
  exact .inr (by simpa using h 1)

namespace Route

variable {S T} (R : Route S T)

structure Flight (θ : ℝ) where
  dialAt : ℝ → Blade I → ℝ
  aperture : ℝ → ℝ
  cont : Continuous dialAt
  swing : Continuous aperture
  start : dialAt 0 = dial r (home I)
  stop : dialAt 1 = finish S T
  first : aperture 0 = θ
  last : aperture 1 = π
  order : ∀ t, aperture t = θ ∨ dialAt t = finish S T
  bound : ∀ t, θ ≤ aperture t ∧ aperture t ≤ π
  mem : ∀ t, dialAt t ∈ R.K

theorem flight (yes : I.canReverse) {θ : ℝ} (p : θ ≤ π) :
    Nonempty (R.Flight θ) := by
  obtain ⟨q,hq⟩ := R.travel yes
  refine ⟨⟨q ∘ early,fun t => π - (π-θ)*late t,q.continuous.comp early_cont,
    continuous_const.sub (continuous_const.mul late_cont),?_,?_,?_,?_,?_,?_,fun t => hq _⟩⟩
  · exact (congrArg q (show early 0 = 0 by apply Subtype.ext; norm_num [early])).trans q.source
  · exact (congrArg q (show early 1 = 1 by apply Subtype.ext; norm_num [early])).trans q.target
  · norm_num [late]
  · norm_num [late]
  · intro t
    rcases order t with h|h
    · exact .inl (by rw [h,mul_one]; ring)
    exact .inr ((congrArg q h).trans q.target)
  · intro t
    have a := sub_nonneg.mpr p
    have v : 0 ≤ late t := le_max_left _ _
    have w : late t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact ⟨by linarith only [mul_le_of_le_one_right a w],sub_le_self _ (mul_nonneg a v)⟩

end Route

#print axioms compact_route
#print axioms Route.flight
end TriangleTree.Book.Clear
