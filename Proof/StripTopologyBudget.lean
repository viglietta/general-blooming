import StripTopologyData
import StripPositiveStage

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Set Complexity SaddleShell
open SaddleMount.Strip.Source (wire sourceRadius sourceBits stations station_count)
open SaddleMount.EffectivePlane (lift)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open FreeNet.Distributed.DividerTree (Support)
open ShellScale (tiny)
open ShellScale.Local (Chart Gauge Reserved Parameters capacity)
open ShellScale.Rational (TripleCost RailBound)

open SaddleMount.Strip.Positive (Budget drift perBlade perSupport)
open ShellScale (tiny_pos tiny_anti tiny_le_one)

def capacityBits (J : SingleCut.Instance m) (j : ℕ) := bits J + j + 4
def travelBits (J : SingleCut.Instance m) (j : ℕ) := precision J + 2*capacityBits J j + 8
def reserveBits (J : SingleCut.Instance m) := precision J + 1

section
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)} {j : X → ℕ}

theorem capacity_time (a : Start s I) (p : Tally s j) : Tally s (fun x => capacityBits (I x) (j x)) :=
  ((bits_time a).add p).add (Tally.const s 4)

theorem travel_time (a : Start s I) (p : Tally s j) : Tally s (fun x => travelBits (I x) (j x)) :=
  ((precision_time a).add ((Tally.const s 2).mul (capacity_time a p))).add (Tally.const s 8)

theorem reserve_time (a : Start s I) : Tally s (fun x => reserveBits (I x)) :=
  (precision_time a).add (Tally.const s 1)
end

theorem groups_le (J : SingleCut.Instance m) (j : ℕ) :
    (groups J:ℝ)+1 ≤ 2^capacityBits J j := by
  have g := (station_count J).2.2
  have k : groups J ≤ capacityBits J j := by
    unfold capacityBits bits sourceBits stations
    unfold SaddleMount.Strip.Source.stages at g
    omega
  exact_mod_cast (show groups J + 1 ≤ 2^capacityBits J j from lt_of_le_of_lt k Nat.lt_two_pow_self)

theorem box_le (J : SingleCut.Instance m) (j : ℕ) :
    10*box J ≤ 2^capacityBits J j := by
  have h : (zeroFile J).length ≤ bits J + j := by unfold bits; omega
  rw [capacityBits,pow_add,mul_comm]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (by norm_num)
    (by norm_num) (by positivity)

theorem allocation (p b : ℕ) {G ε M : ℝ}
    (g : G ≤ 2^b) (hm : 0 ≤ M) (u : M ≤ 2^b)
    (e : 0 ≤ ε) (d : ε ≤ tiny (p+2*b+8)) :
    ε ≤ 1 ∧ 60 * G * ε ≤ 1 ∧
    tiny (p+1) + (ε + perBlade ε M + G * perSupport ε M) + (1+2*M)*ε ≤ 1 ∧
    tiny (p+1) + 2 * (ε + perBlade ε M + G * perSupport ε M) ≤ tiny p := by
  have m : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  let s := (2:ℝ)^b
  have he : ε * (s*s) * 256 ≤ tiny p := by
    have v : (2:ℝ)^(2*b) = s*s := by rw [mul_comm 2 b,pow_mul,pow_two]
    have k : ε * (2^p * (s*s) * 256) ≤ 1 := by
      rw [←show (2:ℝ)^8 = 256 by norm_num,←v,←pow_add,←pow_add]
      exact (le_div_iff₀ (by positivity)).mp d
    rw [tiny,le_div_iff₀ (by positivity)]
    linarith only [k]
  have a : ε ≤ ε*s := le_mul_of_one_le_right e m
  have z : ε*s ≤ ε*(s*s) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) m) e
  have c := mul_le_mul_of_nonneg_right u e
  have f := mul_le_mul_of_nonneg_right g e
  have r := mul_le_mul_of_nonneg_right (mul_le_mul g u hm (by positivity)) e
  have w := tiny_le_one p
  have l : tiny (p+1) * 2 = tiny p := by
    rw [tiny,tiny,pow_succ]
    field_simp
  change M * ε ≤ s * ε at c
  change G * ε ≤ s * ε at f
  change G * M * ε ≤ s * s * ε at r
  unfold perBlade perSupport
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,z,c,f,r,w,he,l,e]

attribute [local irreducible] precision capacityBits

theorem accepted (J : SingleCut.Instance m) (j : ℕ) {ε M η : ℝ}
    (e : 0 ≤ ε) (d : ε ≤ tiny (travelBits J j))
    (h : 10*box J ≤ M) (u : M ≤ 2^capacityBits J j)
    (p : 0 < η) (q : η ≤ tiny (reserveBits J)) :
    Budget (build J) (explicit_scale J) ε M η := by
  have v : 0 ≤ M := le_trans (by unfold box; positivity) h
  obtain ⟨a,b,c,t⟩ := allocation (precision J) (capacityBits J j) (groups_le J j) v u e d
  change tiny (reserveBits J) + drift J ε M + _ ≤ 1 at c
  change tiny (reserveBits J) + 2 * drift J ε M ≤ tiny (precision J) at t
  refine ⟨p,a,b,fit J h,?_,?_⟩
  · exact (add_le_add_left (add_le_add_left q _) _).trans c
  intro r stage i k ne f g x hx y hy
  have l := Uniform.stage_gap (chart_data J) stage ne f g hx hy
  unfold ShellScale.Local.Apart at l
  rw [←precision] at l
  have z : 0 ≤ drift J ε M := by unfold drift perBlade perSupport; positivity
  exact (pow_le_pow_left₀ (by positivity) ((add_le_add_left q _).trans t) 2).trans l

theorem explicit_budget (J : SingleCut.Instance m) (j : ℕ) :
    Budget (build J) (explicit_scale J) (tiny (travelBits J j))
      (2^capacityBits J j) (tiny (reserveBits J)) :=
  accepted J j (tiny_pos _).le le_rfl (box_le J j) le_rfl (tiny_pos _) le_rfl

#print axioms explicit_budget
#print axioms travel_time
#print axioms reserve_time
end PairedInteger.Strip.Topology
end
