import SolverRewrite
import SolverSampleHeight

namespace FiniteDrawing.FiniteZero.Reciprocal
open Signs LeanCanny.ETR Set Bridge.Workspace

variable (n : ℕ) (f : Formula)

def Expands (L : ℕ) (e : Rewrite.Powers) (c : Rewrite.Coefs) : Prop :=
  ∀ (i : Index n f) (z : Index n f → ℝ), negative n f i z =
    ∑ t ∈ Finset.range L, (c (slot n f i) t : ℝ) *
      ∏ j ∈ Finset.range (n+(tests f).length), env n f (unpack n f z) j ^ e (slot n f i) t j

variable {L : ℕ} {e : Rewrite.Powers} {c : Rewrite.Coefs}

theorem embed_root (h : Expands n f L e c) :
    MapsTo (fun p : ℝ × (Index n f → ℝ) => (p.1,env n f (unpack n f p.2)))
      (roots (2*limit f) (negative n f))
      {p | Rewrite.System (n+(tests f).length) (2*limit f) L e c p} := by
  intro p hp
  refine ⟨hp.1,fun j hj => ?_⟩
  obtain ⟨i,rfl⟩ := slot_hit n f hj
  dsimp only
  rw [env_slot,← h i]
  exact hp.2 i

theorem embed_limit (h : Expands n f L e c) (z : Index n f → ℝ)
    (hz : z ∈ rootLimits (2*limit f) (negative n f)) :
    ((0 : ℝ),env n f (unpack n f z)) ∈
      closure {p | Rewrite.System (n+(tests f).length) (2*limit f) L e c p} := by
  have cont : Continuous (fun p : ℝ × (Index n f → ℝ) => (p.1,env n f (unpack n f p.2))) :=
    continuous_fst.prodMk (continuous_pi fun j =>
      (env_cont n f j).comp ((unpack_cont n f).comp continuous_snd))
  exact (embed_root n f h).closure cont hz

theorem embed_sample (h : Expands n f L e c) (z : Index n f → ℝ) (hz : z ∈ sampleSet n f) :
    ((0 : ℝ),env n f (unpack n f z)) ∈
      closure {p | Rewrite.System (n+(tests f).length) (2*limit f) L e c p} :=
  embed_limit n f h z (integer_limits n f hz.2)

#print axioms embed_root
#print axioms embed_limit
#print axioms embed_sample
end FiniteDrawing.FiniteZero.Reciprocal
