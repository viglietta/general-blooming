import SolverContactRadiusPacket

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
noncomputable section

variable {n k : ℕ} {P : Term} {a r ε : ℝ}

def turn (ε : ℝ) (z : Vec (n+1)) : Vec (n+1) := Fin.cons (ε * z 0) (drop z)

theorem turn_cont (n : ℕ) (ε : ℝ) : Continuous (turn (n:=n) ε) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [turn,Fin.cons_zero]
    exact (continuous_const (y:=ε)).mul
      (continuous_apply 0 : Continuous (fun z : Vec (n+1) => z 0))
  | succ j =>
    simpa [turn,drop] using (continuous_apply j.succ : Continuous (fun z : Vec (n+1) => z j.succ))

theorem drop_turn (ε : ℝ) (z : Vec (n+1)) : drop (turn ε z) = drop z := by
  ext i
  simp [turn,drop]

theorem turn_mem (sign : ε^2 = 1) {z : Vec (n+1)} (hz : z ∈ level n P a) :
    turn ε z ∈ level n P a := by
  refine ⟨?_,?_⟩
  · rw [extra_mem,drop_turn,← extra_mem]
    exact hz.1
  · rw [penalty_drop,drop_turn]
    have e := hz.2
    rw [penalty_drop] at e
    simpa [turn,mul_pow,sign] using e

theorem signed {z : Vec (n+1)} (hz : z ∈ level n P a) :
    ∃ ε : ℝ, ε^2 = 1 ∧ turn ε (up (drop z) a) = z := by
  have e := hz.2
  rw [penalty_drop] at e
  have sq : a - penalty 0 (drop z) = (z 0)^2 := by linarith
  have mul : ∃ ε : ℝ, ε^2 = 1 ∧ ε * Real.sqrt (a - penalty 0 (drop z)) = z 0 := by
    rw [sq,Real.sqrt_sq_eq_abs]
    rcases le_total 0 (z 0) with lo|hi
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg lo]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos hi]; ring⟩
  obtain ⟨ε,hε,p⟩ := mul
  refine ⟨ε,hε,?_⟩
  ext i
  cases i using Fin.cases with
  | zero => simpa [turn,up] using p
  | succ j => simp [turn,drop,up]

def base (n k : ℕ) (z : Packet n k) := drop (view n k z)
def raise (n k : ℕ) (ε : ℝ) (x : Vec n) :=
  encode n k (turn ε (up x (size k)))

theorem base_cont (n k : ℕ) : Continuous (base n k) :=
  drop_cont.comp (view_cont n k)

theorem raise_cont (n k : ℕ) (ε : ℝ) : Continuous (raise n k ε) :=
  (encode_cont n k).comp ((turn_cont n ε).comp (at_cont _))

theorem base_raise (x : Vec n) : base n k (raise n k ε x) = x := by
  rw [base,raise,view_encode,drop_turn,drop_up]

def state (n k : ℕ) (P : Term) := locus (width n k) (code n k P)
def group (n k : ℕ) (P : Term) (z : Packet n k) :=
  part (width n k) (code n k P) z

theorem base_mem {z : Packet n k} (hz : z ∈ state n k P) :
    base n k z ∈ inner n P (size k) := drop_mem ((code_zero _).mp hz).2

theorem raise_mem (sign : ε^2 = 1) {x : Vec n} (hx : x ∈ inner n P (size k)) :
    raise n k ε x ∈ state n k P :=
  encode_mem (turn_mem sign (up_mem hx.1 hx.2))

theorem raise_base {z : Packet n k} (hz : z ∈ state n k P) :
    ∃ ε : ℝ, ε^2 = 1 ∧ raise n k ε (base n k z) = z := by
  obtain ⟨ε,hε,e⟩ := signed ((code_zero _).mp hz).2
  exact ⟨ε,hε,by rw [raise,base,e,encode_view hz]⟩

theorem group_minimum {z : Packet n k} (hz : z ∈ state n k P)
    (low : NoMin n P r) :
    ∃ w ∈ group n k P z, penalty 0 (base n k w) ≤ r := by
  have comp : IsCompact (group n k P z) := (compact_code n k P).of_isClosed_subset
    (zero_path_closed (SectionTerms.degree _ _) z) pathComponentIn_subset
  obtain ⟨w,hw,best⟩ := comp.exists_isMinOn ⟨z,mem_pathComponentIn_self hz⟩
    ((penalty_cont 0).comp (base_cont n k)).continuousOn
  have ws : w ∈ state n k P := pathComponentIn_subset hw
  refine ⟨w,hw,le_of_not_gt ?_⟩
  intro high
  obtain ⟨ε,hε,e⟩ := raise_base ws
  obtain ⟨U,op,c⟩ := part_open (width n k) (code n k P) z
  change group n k P z = state n k P ∩ U at c
  have mem : base n k w ∈ (raise n k ε) ⁻¹' U := by
    rw [mem_preimage,e]
    exact (c ▸ hw : w ∈ state n k P ∩ U).2
  obtain ⟨y,hy,t,lt⟩ := lower_of_no_min low _ (base_mem ws).1 high.le _
    (op.preimage (raise_cont n k ε)) mem
  have inner_y : y ∈ inner n P (size k) :=
    ⟨hy,show penalty 0 y ≤ size k from lt.le.trans (base_mem ws).2⟩
  have member : raise n k ε y ∈ group n k P z := by
    rw [c]
    exact ⟨raise_mem hε inner_y,t⟩
  have bound : penalty 0 (base n k w) ≤ penalty 0 (base n k (raise n k ε y)) := best member
  rw [base_raise] at bound
  exact lt.not_ge bound

#print axioms group_minimum
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell
