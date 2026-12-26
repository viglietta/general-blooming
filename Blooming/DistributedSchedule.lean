import DistributedClear

noncomputable section
namespace FreeNet.Distributed
open Relation
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V]

def flow (n : ℕ) (t x : ℝ) := mix x 5 (ramp n t)

theorem flow_bounds {x : ℝ} (hx : |x| ≤ 2) (n : ℕ) (t : ℝ) :
    -2 ≤ flow n t x ∧ flow n t x ≤ 5 := by
  have h := between (ramp_range n t) x 5
  rw [abs_le] at hx
  unfold flow
  grind

theorem flow_order {n m : ℕ} (t x y : ℝ) (h : n < m) :
    flow m t y = y ∨ flow n t x = 5 := by
  have he : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast h
  by_cases a : 5*t ≤ m
  · left
    have z : ramp m t = 0 := max_eq_left (min_le_of_right_le (by linarith))
    simp [flow,z,mix]
  · right
    have o : ramp n t = 1 := by
      unfold ramp
      rw [min_eq_left (by linarith),max_eq_right zero_le_one]
    simp [flow,o,mix]

def run (r : Room E V) (t : ℝ) : Room E V := bundle
  (fun i => flow (stageL i) t (readL r i)) (fun j => flow (stageR j) t (readR r j))

theorem run_clear (G : Network E V) (j₀ : V) (key : E) (hs : ∀ j, (G.gate j).simple)
    (goal : G.legal fun _ => true) (t : ℝ) :
    run (start G (fun _ => true)) t ∈ clear G j₀ key := by
  let r := start G (fun _ => true)
  have ll (i : L (X E V)) : |readL r i| ≤ 2 := by
    rcases i with (i|i)|_|_|_|_|_ <;> norm_num [readL,r,start,enc]
  have rr (j : R (Y E V)) : |readR r j| ≤ 2 := by
    rcases j with (j|j)|_|_|_
    · exact (G.initial goal j).1
    all_goals norm_num [readR,r,start]
  have lo : 2 ≤ flow (finishAt E V) t 2 := by
    unfold flow
    have h := between (ramp_range (finishAt E V) t) 2 5
    grind
  apply clearance G j₀ key hs
  · intro i; rw [run,bundle_L]; exact flow_bounds (ll i) _ _
  · intro j; rw [run,bundle_R]; exact flow_bounds (rr j) _ _
  · intro i j le
    rw [run,bundle_R,bundle_L]
    exact (flow_order t _ _ le).imp_left (fun eq => eq.trans_le (abs_le.mp (rr j)).2)
  · intro i j le
    rw [run,bundle_R,bundle_L]
    exact (flow_order t _ _ le).imp_left (fun eq => eq.trans_le (abs_le.mp (ll i)).2)
  · exact .inr lo
  · intro j
    let b := G.selectors (fun _ => true) j
    change (G.gate j).tests _ _ (flow (finishAt E V + 1) t b)
    rcases flow_order t 2 b (Nat.lt_succ_self (finishAt E V)) with e|e
    · rw [e]
      apply Gate.mono (G.initial goal j).2
      intro i hi
      left
      unfold Network.score
      rw [ite_eq_left (show G.pos j i = true from hi.symm)]
      exact lo
    · have all : ∀ i, bits (run r t) i = 5 := fun _ => e
      change (G.gate j).tests (fun i => 2 ≤ G.score (bits (run r t)) j i ∨ bits (run r t) i = 5) _ _
      cases G.gate j <;> simp [Gate.tests,all]

def stretch (E V : Type) [Fintype E] [Fintype V] (z : ℝ) := ((finishAt E V:ℝ)+2)*z/5

omit [FreeNet.SerialTag E] [FreeNet.SerialTag V] in
theorem run_ends (r : Room E V) : run r (stretch E V 0) = r ∧
    run r (stretch E V 1) = Network.released := by
  have a (n : ℕ) (x : ℝ) : flow n (stretch E V 0) x = x := by
    have z : ramp n (stretch E V 0) = 0 := by
      apply max_eq_left
      apply min_le_of_right_le
      simp [stretch]
    simp [flow,mix,z]
  have b (n : ℕ) (x : ℝ) (h : n ≤ finishAt E V+1) : flow n (stretch E V 1) x = 5 := by
    have he : (n:ℝ) ≤ (finishAt E V:ℝ)+1 := by exact_mod_cast h
    have z : ramp n (stretch E V 1) = 1 := by
      unfold ramp stretch
      rw [min_eq_left (by linarith),max_eq_right zero_le_one]
    simp [flow,mix,z]
  have lb (i : L (X E V)) : stageL i ≤ finishAt E V + 1 := by
    rcases i with (i|⟨k,x⟩)|_|_|_|_|_ <;> simp only [stageL,finishAt] <;> omega
  have rb (i : R (Y E V)) : stageR i ≤ finishAt E V + 1 := by
    rcases i with (i|⟨k,x⟩)|_|_|_ <;> simp only [stageR,finishAt] <;> omega
  constructor
  · simp only [run,a,bundle,readL,readR]
    apply Prod.ext
    · rfl
    funext i; cases i <;> rfl
  · have l (i : L (X E V)) := b _ (readL r i) (lb i)
    have k (i : R (Y E V)) := b _ (readR r i) (rb i)
    simp only [run,l,k,bundle,Network.released]
    apply Prod.ext
    · rfl
    funext i; cases i <;> rfl

theorem open_path (G : Network E V) (j₀ : V) (key : E) (hs : ∀ j, (G.gate j).simple)
    (goal : G.legal fun _ => true) :
    JoinedIn (clear G j₀ key) (start G fun _ => true) Network.released := by
  let r := start G (fun _ => true)
  have hc : Continuous (fun z => run r (stretch E V z)) := by
    unfold run stretch bundle flow mix ramp
    apply Continuous.prodMk
    · fun_prop
    · apply continuous_pi; intro k; cases k <;> simp only <;> fun_prop
  refine JoinedIn.ofLine hc.continuousOn (run_ends r).1 (run_ends r).2 ?_
  rintro _ ⟨z,_,rfl⟩
  exact run_clear G j₀ key hs goal _

#print axioms open_path
end FreeNet.Distributed
