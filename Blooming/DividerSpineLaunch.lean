import DividerSpineRouting
import DividerSpineShallow
import DividerPoseSafeAngle

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open SaddleShell SaddleShell.DividerMotion Real
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} {Z : Scheme I} {S : Scale I r D}
namespace Launch
variable (L : Z.Launch S)

structure Track where
  A : Z.Joints S
  initial : A.At 0 L.σ (Front.dial r (home I))
  route : I.canReverse → ∀ u ∈ UnitRange, ∃ (σ : ℝ) (q : Blade I → ℝ),
    A.At u σ q ∧ 0 ≤ σ ∧ σ ≤ L.σ ∧ (∀ i, Active (A.get i).start ((A.get i).angle u)) ∧
      Z.Gap S L.η (bent I σ) q

theorem track : Nonempty L.Track := by
  let start := Z.angle S L.σ (Front.dial r (home I))
  by_cases yes : I.canReverse
  · obtain ⟨F,he,hη⟩ := L.path yes
    have h₀ (i : Tile I) : Z.angle S (F.σ 0) (F.q 0) i = start i := by
      rw [F.start,he]
    let A : Z.Joints S :=
      ⟨fun i => ⟨(Z.frame S i).basis,(Z.frame S i).rigid,start i,L.initial i,
        fun u => Z.angle S (F.σ u) (F.q u) i,F.cont i,h₀ i,F.finish i⟩,fun _ => rfl⟩
    refine ⟨⟨A,h₀,?_⟩⟩
    intro _ u hu
    refine ⟨F.σ u,F.q u,fun _ => rfl,(F.span u).1,(F.span u).2.trans_eq he,?_,?_⟩
    · intro i
      have e := F.act u hu i
      rw [h₀] at e
      exact e
    · rw [← hη]; exact F.ht u hu
  let A : Z.Joints S :=
    ⟨fun i => ⟨(Z.frame S i).basis,(Z.frame S i).rigid,start i,L.initial i,
      fun u => (1-u)*start i + u*π,by fun_prop,by simp,by simp⟩,fun _ => rfl⟩
  exact ⟨⟨A,fun i => (A.get i).zero,fun h => (yes h).elim⟩⟩

namespace Track
variable {L} (T : L.Track)

theorem finish : T.A.At 1 0 (Front.finish Z S) := by
  intro i
  rw [(T.A.get i).finish,Z.end_angle]

theorem start (i : Tile I) :
    (T.A.get i).start = Z.angle S L.σ (Front.dial r (home I)) i :=
  (T.A.get i).zero.symm.trans (T.initial i)

theorem shallow {σ u : ℝ} {q : Blade I → ℝ} (e : T.A.At u σ q) (h : 0 ≤ σ) (g : σ ≤ L.σ) :
    ∀ i j, Z.link i j → Shallow (Z.list T.A.get i) u := by
  apply Z.shallow_path T.A.get L.small ⟨L.sz.le,L.smax⟩
  intro p
  rw [e _,T.start]
  change |π-σ-(π-L.σ)| ≤ L.σ
  rw [abs_le]
  constructor <;> linarith

theorem start_safe (h : L.σ ≤ π/3) : T.A.build.Safe L.η 0 := by
  refine T.A.safe T.initial L.inner ?_ (T.shallow T.initial L.sz.le le_rfl)
  intro i
  rw [T.start,T.initial]
  exact Z.active_angle S ⟨L.sz,h⟩ ⟨L.sz.le,le_rfl⟩ (Front.start_stage Z S) i

theorem finish_safe (h : L.σ ≤ π/3) : T.A.build.Safe L.η 1 := by
  refine T.A.safe T.finish L.outer ?_ (T.shallow T.finish le_rfl L.sz.le)
  intro i
  rw [T.start,T.finish]
  exact Z.active_angle S ⟨L.sz,h⟩ ⟨le_rfl,L.sz.le⟩ (Front.stop_stage Z S) i

theorem safe (yes : I.canReverse) (u : ℝ) (hu : u ∈ UnitRange) : T.A.build.Safe L.η u := by
  obtain ⟨σ,q,e,h,g,a,b⟩ := T.route yes u hu
  exact T.A.safe e b a (T.shallow e h g)

def landing : T.A.build.Landing L.η := T.A.landing T.finish L.outer

#print axioms safe
#print axioms landing
#print axioms track
end Track
end Launch
end FreeNet.Distributed.Twelve.Scheme
