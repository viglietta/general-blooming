import SolverInterpolate
import SolverIndexedPoly

namespace FiniteDrawing.FiniteZero.Reciprocal
open Signs LeanCanny.ETR Set Bridge.Workspace
open Grid (point Moments interpolate extract exponent)

variable (n : ℕ) (f : Formula)
variable {w F : ℕ → ℕ → ℤ}

def GridValues (F : ℕ → ℕ → ℤ) : Prop :=
  ∀ (i : Index n f) (u : ℕ), (F (slot n f i) u : ℝ) =
    negative n f i (point (slot n f) (2*limit f) u)

theorem recover (hw : Moments (2*limit f) w) (hF : GridValues n f F)
    (i : Index n f) (z : Index n f → ℝ) :
    let k := n+(tests f).length
    let D := 2*limit f
    (Grid.scale D w : ℝ)^k * negative n f i z =
      ∑ t ∈ Finset.range ((D+1)^k), (extract k D w F (slot n f i) t : ℝ) *
        ∏ j ∈ Finset.range k, env n f (unpack n f z) j ^ exponent k D t j := by
  have h := Grid.interpolation (fun z => env n f (unpack n f z)) (slot n f)
    (slot_lt n f) (env_slot n f) (fun _ => slot_hit n f) (negative_bound n f i).real w hw z
  dsimp only
  rw [← h]
  simp only [interpolate,extract,Int.cast_sum,Int.cast_mul,hF i]

theorem embed_grid (hw : Moments (2*limit f) w) (hF : GridValues n f F)
    (z : Index n f → ℝ) (hz : z ∈ sampleSet n f) :
    let k := n+(tests f).length
    let D := 2*limit f
    ((0 : ℝ),env n f (unpack n f z)) ∈ closure
      {p | Rewrite.System k D ((D+1)^k) (fun _ => exponent k D) (extract k D w F) p} := by
  let k := n+(tests f).length
  let D := 2*limit f
  let a := (Grid.scale D w : ℝ)^k
  have pos : 0 < a := pow_pos (Grid.scale_real_pos hw) k
  let R := {p | Rewrite.System k D ((D+1)^k) (fun _ => exponent k D) (extract k D w F) p}
  let φ := fun p : ℝ × (Index n f → ℝ) => (a*p.1,env n f (unpack n f p.2))
  have cont : Continuous φ :=
    (continuous_const.mul continuous_fst).prodMk (continuous_pi fun j =>
      (env_cont n f j).comp ((unpack_cont n f).comp continuous_snd))
  have sub : MapsTo φ (roots D (negative n f)) R := by
    intro p hp
    refine ⟨mul_pos pos hp.1,fun j hj => ?_⟩
    obtain ⟨i,rfl⟩ := slot_hit n f hj
    dsimp only [φ]
    rw [env_slot,mul_assoc,hp.2 i]
    exact recover n f hw hF i p.2
  have m := sub.closure cont (integer_limits n f hz.2)
  simp only [φ,mul_zero] at m
  exact m

#print axioms recover
#print axioms embed_grid
end FiniteDrawing.FiniteZero.Reciprocal
