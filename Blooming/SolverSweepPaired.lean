import SolverSweepPolynomialGap

namespace FiniteDrawing.FiniteZero.Sweep
open Filter Topology Set Bridge.Workspace.Extremum
noncomputable section

variable {n M N d : ℕ} {K : Set (Fin n → ℝ)} {t : (Fin n → ℝ) → ℝ}

def splitPair (n : ℕ) (z : Fin (n+n) → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => z ⟨i.val,by omega⟩,fun i => z ⟨n+i.val,by omega⟩)

def mergePair (p : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin (n+n)) :=
  if h : i.val < n then p.1 ⟨i.val,h⟩ else p.2 ⟨i.val-n,by omega⟩

theorem split_merge (p : (Fin n → ℝ) × (Fin n → ℝ)) : splitPair n (mergePair p) = p := by
  apply Prod.ext
  · funext i
    simp [splitPair,mergePair]
  · funext i
    simp [splitPair,mergePair]

theorem continuous_split (n : ℕ) : Continuous (splitPair n) :=
  (continuous_pi (fun _ => continuous_apply _)).prodMk
    (continuous_pi (fun _ => continuous_apply _))

def pairSet (K : Set (Fin n → ℝ)) (t : (Fin n → ℝ) → ℝ) (a : ℝ) :=
  splitPair n ⁻¹' (fiber K t a ×ˢ fiber K t a)

def cost (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ := ∑ i, (p.1 i - p.2 i)^2

def pairedCost (n : ℕ) (z : Fin (n+n) → ℝ) := cost (splitPair n z)

theorem cost_cont (n : ℕ) : Continuous (cost (n:=n)) :=
  continuous_finsetSum _ (fun i _ => (((continuous_apply i).comp continuous_fst).sub
    ((continuous_apply i).comp continuous_snd)).pow _)

theorem cost_pos (p : (Fin n → ℝ) × (Fin n → ℝ)) (ne : p.1 ≠ p.2) : 0 < cost p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

theorem paired_minimum {a v : ℝ} (h : LocalMinimum (fiber K t a) cost v) :
    ∃ z ∈ pairSet K t a, pairedCost n z = v ∧
      ∀ᶠ y in 𝓝[pairSet K t a] z, pairedCost n z ≤ pairedCost n y := by
  obtain ⟨p,hp,eq,best⟩ := h
  refine ⟨mergePair p,by rwa [pairSet,mem_preimage,split_merge],by rwa [pairedCost,split_merge],?_⟩
  have maps : MapsTo (splitPair n) (pairSet K t a) (fiber K t a ×ˢ fiber K t a) := fun _ h => h
  have lim := ((continuous_split n).continuousWithinAt
    (x:=mergePair p)).tendsto_nhdsWithin maps
  rw [split_merge] at lim
  simp only [pairedCost,split_merge]
  exact lim.eventually best

variable {c : ℕ → ℕ → ℕ → ℝ}

theorem paired_law (law : ∀ a, Uniform (pairSet K t a) (pairedCost n)
    M N (atParameter d c a) (· ≤ ·)) (a v : ℝ) (h : LocalMinimum (fiber K t a) cost v)
    (u : ℕ) (hu : u < (M+1)^(n+n+1)) : twoValue N d (c u) a v = 0 := by
  obtain ⟨z,hz,rfl,best⟩ := paired_minimum h
  exact local_coeff (law a) hz best u hu

theorem paired_cuts (comp : IsCompact K) (cont : ContinuousOn t K)
    (law : ∀ a, Uniform (pairSet K t a) (pairedCost n) M N (atParameter d c a) (· ≤ ·))
    (nz : ∃ u < (M+1)^(n+n+1), ∃ b ≤ N, ∃ i ≤ d, c u b i ≠ 0) :
    ∃ E : Set ℝ, E.Finite ∧ E.ncard ≤ d ∧ Gap K t Eᶜ := by
  obtain ⟨u,hu,ne⟩ := nz
  exact gap_cuts comp cont (cost_cont n) (by simp [cost]) cost_pos ne
    (fun a v h => paired_law law a v h u hu)

end
#print axioms paired_cuts
end FiniteDrawing.FiniteZero.Sweep
