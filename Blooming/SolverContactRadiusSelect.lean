import SolverSweepPick
import SolverAxisSingle

namespace Bridge.Workspace.Envelope
open Complexity FiniteDrawing.FiniteZero Thom Finset Sweep.Pick
noncomputable section

def pack (H : ℕ) (p : ℕ → ℤ) : Polar.Table := fun b i => p (b*(H+1)+i)
def cube (q : Polar.Table) : Cube := fun _ b u => q u b
def idx (H K : ℕ) (q : Polar.Table) := exp 1 K ((H+1)^2-1) (cube q)
def select (H K : ℕ) (q : Polar.Table) : Polar.Table :=
  pack H (fun u => q u (idx H K q))

theorem pack_eval (H : ℕ) (q : Polar.Table) (b : ℕ) (T : ℕ → ℝ) :
    Param.Bivariate H H (pack H (fun u => q u b)) (T 0) (T 1) = Polar.row 2 H q T b := by
  unfold Param.Bivariate Extremum.twoValue Thom.value Polar.row
  rw [pow_two,Grid.sum_blocks]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have lt := mem_range.mp hi
  have top := mem_range.mp hj
  have lo : (j*(H+1)+i)%(H+1) = i := by
    rw [Nat.add_comm _ i,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  have up : (j*(H+1)+i)/(H+1) = j := by
    rw [Nat.add_comm _ i,Nat.add_mul_div_right _ _ (Nat.succ_pos _),Nat.div_eq_of_lt lt,zero_add]
  simp [pack,prod_range_succ,Rewrite.digits,Radix.get,lo,up,Nat.mod_eq_of_lt top,mul_assoc]

theorem select_ok {H K : ℕ} {q : Polar.Table}
    (nz : ∃ u < (H+1)^2, ∃ b ≤ K, q u b ≠ 0) :
    idx H K q ≤ K ∧ Param.BivarNZ H H (select H K q) ∧
      ∀ b < idx H K q, ∀ T, Polar.row 2 H q T b = 0 := by
  obtain ⟨u,hu,b,hb,ne⟩ := nz
  have live : ∃ a < 1, ∃ j ≤ K, ∃ i ≤ (H+1)^2-1, cube q a j i ≠ 0 :=
    ⟨0,Nat.zero_lt_one,b,hb,u,by omega,ne⟩
  obtain ⟨_,le,⟨i,hi,ng⟩,low⟩ := pair_ok live
  have pos : 0 < (H+1)^2 := by positivity
  have bd : i < (H+1)^2 := by omega
  rw [pow_two] at bd
  refine ⟨le,⟨i/(H+1),Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr bd),
    i%(H+1),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)),?_⟩,?_⟩
  · unfold select pack
    rw [Nat.div_add_mod']
    exact ng
  · intro j hj T
    apply sum_eq_zero
    intro w hw
    have ht := mem_range.mp hw
    have eq : q w j = 0 := low j hj w (by omega)
    simp [eq]

theorem select_space {X : Type} {s : X → Word} {H K : X → ℕ} {q : X → Polar.Table}
    (hH : Short s H) (hK : Short s K) (hq : Walk.Entries s q) :
    Walk.Entries s (fun x => select (H x) (K x) (q x)) := by
  have read : Polar.WeightAccess s (fun x => cube (q x)) := by
    intro Y v x u b i ctx hu hb hi
    exact hq x ctx hi hb
  intro Y v x b i ctx hb hi
  have hd := (hH.lift x ctx).succ
  have rd := distance (c:=fun x => cube (q x)) read (Short.const s 1) hK
    ((hH.succ.mul hH.succ).sub (Short.const s 1)) x ctx ((hb.mul hd).add hi)
  simp only [select,pack,idx,pow_two,cube] at rd ⊢
  exact rd

#print axioms select_ok
#print axioms select_space
end
end Bridge.Workspace.Envelope
