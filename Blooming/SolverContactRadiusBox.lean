import SolverContactRadiusBits
import SolverBoxBoundarySplit

namespace FiniteDrawing.FiniteZero.ContactRadius
open Thom Filter Topology LeanCanny.ETR Bridge.Workspace Finset
open BoxBoundary (Vanishes expand_top box_eq both_of_frontier)
open Extremum (box Both)
noncomputable section

variable {k M : ℕ} {c : ℕ → ℤ} {K : ℝ → ℝ → Set (Fin k → ℝ)}
    {v : (Fin k → ℝ) → ℝ}

def region (K : ℝ → ℝ → Set (Fin k → ℝ)) (v : (Fin k → ℝ) → ℝ) :
    Set (Fin (k+4) → ℝ) :=
  {p | ∃ x ∈ box (K (p ⟨k+2,by omega⟩) (p ⟨k+3,by omega⟩)) (Formula.extend p),
    v x = p ⟨k+1,by omega⟩}

def packet (k : ℕ) (t u : ℝ) (T : ℕ → ℝ) (w : ℝ) (i : Fin (k+4)) : ℝ :=
  if i.val = k+3 then u else if i.val = k+2 then t else if i.val = k+1 then w else T i.val

theorem packet_cont (k : ℕ) (t u : ℝ) (T : ℕ → ℝ) :
    Continuous (packet k t u T) := by
  apply continuous_pi
  intro i
  by_cases h : i.val = k+1
  · simp [packet,h]
    exact continuous_id
  · simpa [packet,h] using
      (continuous_const : Continuous
        (fun _ : ℝ => if i.val = k+3 then u else if i.val = k+2 then t else T i.val))

theorem packet_low (t u : ℝ) (T : ℕ → ℝ) (w : ℝ) :
    ∀ j < k+1, Formula.extend (packet k t u T w) j = T j := by
  intro j hj
  simp [Formula.extend,packet,show j < k+4 by omega,
    show j ≠ k+3 by omega,show j ≠ k+2 by omega,hj.ne]

theorem packet_spec (K : ℝ → ℝ → Set (Fin k → ℝ)) (v : (Fin k → ℝ) → ℝ)
    (t u : ℝ) (T : ℕ → ℝ) (w : ℝ) :
    packet k t u T w ∈ region K v ↔ ∃ x ∈ box (K t u) T, v x = w := by
  rw [region,Set.mem_ofPred_eq,box_eq _ (packet_low t u T w)]
  simp [packet]

def raw (k M : ℕ) (c : ℕ → ℤ) (a : ℕ) : Table :=
  fun i b j => c (i*(M+1)^(k+3)+(j*(M+1)^(k+2)+(b*(M+1)^(k+1)+a)))

def atRadii (k M : ℕ) (c : ℕ → ℤ) (t u : ℝ) (a b : ℕ) :=
  value M (fun j => value M (fun i => (raw k M c a i b j : ℝ)) u) t

theorem two_law (van : Vanishes (region K v) M c) (t u : ℝ) :
    Both (K t u) v M M (atRadii k M c t u) := by
  apply both_of_frontier (packet_cont k t u) (packet_spec K v t u)
  intro T w fr
  let S := Formula.extend (packet k t u T w)
  have top := expand_top (k+3) M (fun a => (c a : ℝ)) S S u (fun _ _ => rfl)
    (by simp [S,Formula.extend,packet])
  have mid := expand_top (k+2) M
    (fun a => value M (fun i => (c (i*(M+1)^(k+3)+a) : ℝ)) u)
    S S t (fun _ _ => rfl) (by simp [S,Formula.extend,packet])
  have bot := expand_top (k+1) M
    (fun a => value M (fun j =>
      value M (fun i => (c (i*(M+1)^(k+3)+(j*(M+1)^(k+2)+a)) : ℝ)) u) t)
    S T w (packet_low t u T w) (by simp [S,Formula.extend,packet])
  exact ((top.trans mid).trans bot).symm.trans (van _ fr)

theorem rearrange (k M : ℕ) (c : ℕ → ℤ) (t u : ℝ) (a : ℕ) (w : ℝ) :
    value M (atRadii k M c t u a) w = equation M M M (realTable (raw k M c a)) t u w := by
  simp only [atRadii,equation,Extremum.twoValue,realTable,row,value,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem local_equation (van : Vanishes (region K v) M c)
    {t u : ℝ} {x : Fin k → ℝ} (hx : x ∈ K t u)
    (low : ∀ᶠ y in 𝓝[K t u] x, v x ≤ v y) {a : ℕ} (ha : a < (M+1)^(k+1)) :
    equation M M M (realTable (raw k M c a)) t u (v x) = 0 :=
  (rearrange k M c t u a (v x)).symm.trans
    ((two_law van t u).local_equation hx (.inl low) a ha)

theorem packet_nonzero (nz : ∃ p < (M+1)^(k+4), c p ≠ 0) :
    ∃ a < (M+1)^(k+1), Active M M M (raw k M c a) := by
  obtain ⟨p,hp,ne⟩ := nz
  rw [show k+4 = k+3+1 from rfl,pow_succ'] at hp
  let m := (M+1)^(k+3)
  let i := p/m
  have pos : 0 < m := pow_pos (Nat.succ_pos _) _
  have le : i ≤ M := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr hp)
  let e (u : ℕ) := c (i*m+u)
  have hit : ∃ l < (M+1)^(k+3), e l ≠ 0 := by
    refine ⟨p%m,Nat.mod_lt _ pos,?_⟩
    unfold e i
    rw [Nat.div_add_mod']
    exact ne
  obtain ⟨a,ha,b,hb,j,hj,n⟩ := BoxBoundary.cube_nonzero hit
  exact ⟨a,ha,i,le,b,hb,j,hj,n⟩

private theorem append_bound {a b d : ℕ} (ha : a < (M+1)^d) (hb : b ≤ M) :
    b*(M+1)^d+a < (M+1)^(d+1) := by
  rw [pow_succ']
  exact lt_of_lt_of_le (Nat.add_lt_add_left ha _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hb))

theorem packet_height {a H : ℕ} (ha : a < (M+1)^(k+1))
    (h : ∀ z < (M+1)^(k+4), (c z).natAbs < H) :
    Height M M M H (raw k M c a) := by
  intro i hi b hb j hj
  exact (h _ (append_bound (append_bound (append_bound ha hb) hj) hi)).le

#print axioms two_law
#print axioms local_equation
#print axioms packet_nonzero
#print axioms packet_height
end
end FiniteDrawing.FiniteZero.ContactRadius
