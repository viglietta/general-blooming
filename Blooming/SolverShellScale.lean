import DividerSpineInvariantModel
import BitPhysical
import SolverPadding

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open Complexity ConvexUnfolding Bridge.GateInit
open Bridge.Emit (ones ones_length)
open FiniteDrawing.Compile (unary_product)
open FiniteDrawing.Compile.Indexed (ones_add)
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000

@[irreducible] def cap (t : ℕ) := 20 * (t + 40) + 65
@[irreducible] def bits (b : ℕ) := 100 * ((b + 1) * (b + 1))
def front (b : ℕ) : ℝ := 1 / 2 ^ bits b
def lever (b : ℕ) : ℝ := 2 ^ (4 + b)

theorem bits_poly : PolynomialBound (fun t => bits (cap t)) := by
  unfold bits cap
  have c := PolynomialBound.constant
  have a := (((c 20).mul (PolynomialBound.identity.add (c 40))).add (c 65)).add (c 1)
  exact (c 100).mul (a.mul a)

private theorem high (b : ℕ) : 20 + 5*b ≤ bits b := by
  unfold bits
  nlinarith

private theorem cap_real {n b : ℕ} (h : n ≤ b) : (n:ℝ) ≤ (2:ℝ)^b := by
  exact_mod_cast h.trans (Nat.lt_two_pow_self (n:=b)).le

theorem lever_room {n b : ℕ} (h : n ≤ b) : (n:ℝ) ≤ lever b / 3 := by
  rw [lever,pow_add]
  linarith only [cap_real h,Nat.cast_nonneg (α:=ℝ) n]

theorem front_space {n b : ℕ} (h : n ≤ b) : Space (front b) n := by
  have q := high b
  have p : 0 < front b := by unfold front; positivity
  have d : (1000000:ℝ) ≤ (2:ℝ)^bits b :=
    calc
      _ ≤ (2:ℝ)^20 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have sm : SaddleMount.Pair.Small (front b) := by
    refine ⟨p,?_⟩
    unfold front
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1000000) d
  refine ⟨sm,?_,?_⟩
  · have e : (n:ℝ)*1000 ≤ (2:ℝ)^bits b :=
      calc
        _ ≤ (2:ℝ)^b * 2^10 :=
          mul_le_mul (cap_real h) (by norm_num) (by norm_num) (by positivity)
        _ = (2:ℝ)^(b+10) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 1000 * front b)]
    calc
      _ = (n:ℝ)*1000 / 2^bits b := by unfold front; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr e
  · have e : (100000:ℝ) * 16^n < (2:ℝ)^bits b :=
      calc
        _ < (2:ℝ)^17 * 16^n := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        _ = (2:ℝ)^(17+4*n) := by rw [pow_add,pow_mul]; norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sm.mono (i:=40) (j:=1) (by decide))
      (by norm_num : (0:ℝ) ≤ 100))
    rw [pow_one,DividerSpine.pitch,lt_div_iff₀ (by positivity : (0:ℝ) < 1000*16^n)]
    calc
      _ = (100000:ℝ)*16^n / 2^bits b := by unfold front; ring
      _ < 1 := (div_lt_one (by positivity)).mpr e

private theorem lever_pow (b : ℕ) :
    1000 * lever b ≤ (2:ℝ)^(14+b) ∧ 200000 * lever b ≤ (2:ℝ)^(22+b) := by
  unfold lever
  rw [pow_add,pow_add,pow_add]
  constructor <;> linarith only [show (0:ℝ) < 2^b by positivity]

theorem level_budget {m b : ℕ} (h : m ≤ 2*b) :
    200000 * lever b * levels (front b) (lever b) m ≤ (front b)^44 := by
  obtain ⟨v,u⟩ := lever_pow b
  have z : 0 < lever b := by unfold lever; positivity
  have a : 200000 * lever b * (1000 * lever b)^m ≤ (2:ℝ)^bits b :=
    calc
      _ ≤ (2:ℝ)^(22+b) * ((2:ℝ)^(14+b))^m :=
        mul_le_mul u (pow_le_pow_left₀ (by positivity) v m) (by positivity) (by positivity)
      _ = (2:ℝ)^(22+b+(14+b)*m) := by rw [← pow_mul,← pow_add]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        unfold bits
        nlinarith [Nat.mul_le_mul_left (14+b) h]
  calc
    _ = (front b)^44 * (200000 * lever b * (1000 * lever b)^m / 2^bits b) := by
      rw [levels,pow_succ]
      unfold front
      ring
    _ ≤ _ := mul_le_of_le_one_right (by unfold front; positivity)
      ((div_le_one (by positivity)).mpr a)

variable {n : ℕ} (I : SingleCut.Instance n)

def bound := cap (Source.Wire.wiring I).length

theorem dimensions :
    Fintype.card (Row I) ≤ bound I ∧ Fintype.card (Col I) ≤ bound I ∧ groups I ≤ bound I := by
  obtain ⟨l,r⟩ := counts I
  have s := Twelve.linear I
  change Fintype.card (Row I) = 5 * budget I + 47 at l
  change Fintype.card (Col I) = 5 * budget I + 65 at r
  unfold budget at l r
  unfold bound cap groups
  omega

theorem admissible :
    RoomFor I (lever (bound I)) ∧ Scale I (front (bound I)) (lever (bound I)) := by
  obtain ⟨l,r,g⟩ := dimensions I
  have large : 12 ≤ lever (bound I) :=
    calc
      _ ≤ (2:ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  refine ⟨⟨large,lever_room l,lever_room r⟩,front_space l,front_space r,
    by linarith only [large],?_⟩
  exact fun m hm => level_budget (hm.trans (Nat.mul_le_mul_left _ g))

private theorem realize (Z : Scheme I) {r D ε δ : ℝ} (room : RoomFor I D) (S : Scale I r D)
    (he : 0 < ε) (hd : 0 < δ) :
    ∃ B : Model I, B.Z = Z ∧ B.r = r ∧ B.D = D ∧
      0 < B.σ ∧ B.σ ≤ ε ∧ B.δ = δ ∧ B.Faithful ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse := by
  obtain ⟨e,p,h⟩ := Hinge.near S.left.pos
  obtain ⟨L,hL,sz,T,μ,g,_,_,_,_,_,_,good⟩ := Z.realize S (lt_min he p) hd
  let B : Model I := ⟨Z,r,D,room,S,L.σ,
    h _ L.sz (le_min_iff.mp hL).2,T.A,T.initial,μ,L.η,δ,g,
    T.start_safe sz,T.finish_safe sz,T.landing⟩
  refine ⟨B,rfl,rfl,rfl,L.sz,(le_min_iff.mp hL).1,rfl,good,fun rule => ?_⟩
  exact (B.canonical_iff rule).symm.trans (B.iff good rule)

theorem model (Z : Scheme I) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ B : Model I, B.Z = Z ∧ B.r = front (bound I) ∧ B.D = lever (bound I) ∧
      0 < B.σ ∧ B.σ ≤ ε ∧ B.δ = δ ∧ B.Faithful ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse :=
  realize I Z (admissible I).1 (admissible I).2 he hd

def powWord (k : ℕ) : Word := List.replicate k false ++ [true]

theorem powWord_value (k : ℕ) : Bridge.Controller.value (powWord k) = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : powWord (k+1) = false :: powWord k := by
      simp only [powWord,List.replicate_succ,List.cons_append]
    rw [e,Bridge.Controller.value,ih,Nat.pow_succ,Nat.mul_comm]
    simp

def frontLiteral (w : Word) : Physical.Formula :=
  .literal false [true] (powWord (bits (cap w.length)))

def leverLiteral (w : Word) : Physical.Formula :=
  .literal false (powWord (4 + cap w.length)) [true]

theorem front_exact (w : Word) : (frontLiteral w).eval = front (cap w.length) := by
  rw [frontLiteral,Physical.Formula.eval,powWord_value]
  simp [Bridge.Controller.value,front]

theorem lever_exact (w : Word) : (leverLiteral w).eval = lever (cap w.length) := by
  rw [leverLiteral,Physical.Formula.eval,powWord_value]
  simp [Bridge.Controller.value,lever]

private theorem add_cost {f g : Word → ℕ}
    (a : PolyTime (fun w => ones (f w))) (b : PolyTime (fun w => ones (g w))) :
    PolyTime (fun w => ones (f w + g w)) :=
  polyTime_congr (fun _ => ones_add _ _) (cat_poly a b)

private theorem cap_cost : PolyTime (fun w : Word => ones (cap w.length)) := by
  unfold cap
  have len : PolyTime (fun w : Word => ones w.length) := repeat_poly true polyTime_id
  have s := add_cost (f:=List.length) (g:=fun _ => 40) len (const_poly _)
  exact add_cost (f:=fun w => 20*(w.length+40)) (g:=fun _ => 65)
    (unary_product (f:=fun _ => 20) (g:=fun w => w.length+40) (const_poly _) s) (const_poly _)

private theorem powWord_cost {f : Word → ℕ} (h : PolyTime (fun w => ones (f w))) :
    PolyTime (fun w => powWord (f w)) := by
  apply polyTime_congr _ (cat_poly (repeat_poly false h) (const_poly [true]))
  intro w
  simp only [ones_length,powWord]

theorem front_cost : PolyTime (fun w => (frontLiteral w).code) := by
  let f (w : Word) := cap w.length + 1
  have a : PolyTime (fun w => ones (f w)) :=
    add_cost (f:=fun w => cap w.length) (g:=fun _ => 1) cap_cost (const_poly _)
  have b : PolyTime (fun w : Word => ones (bits (cap w.length))) := by
    unfold bits
    exact unary_product (f:=fun _ => 100) (g:=fun w => f w * f w) (const_poly _)
      (unary_product (f:=f) (g:=f) a a)
  exact cat_poly (const_poly [false,false])
    (pair_poly (const_poly [true]) (powWord_cost (f:=fun w => bits (cap w.length)) b))

theorem lever_cost : PolyTime (fun w => (leverLiteral w).code) := by
  have a := add_cost (f:=fun _ => 4) (g:=fun w => cap w.length) (const_poly _) cap_cost
  exact cat_poly (const_poly [false,false])
    (pair_poly (powWord_cost (f:=fun w => 4 + cap w.length) a) (const_poly [true]))

def parameters (w : Word) : Word :=
  pairWords (frontLiteral w).code (leverLiteral w).code

theorem sender : PolyTime (fun w => parameters (Source.Wire.writer w)) :=
  polyTime_comp (g:=parameters) (f:=Source.Wire.writer)
    (pair_poly front_cost lever_cost) Source.Wire.writer_poly

theorem sender_spec :
    let w := Source.Wire.writer (Bridge.NCLWord.encode I)
    RoomFor I (leverLiteral w).eval ∧ Scale I (frontLiteral w).eval (leverLiteral w).eval := by
  dsimp only
  rw [Source.Wire.writer_spec,front_exact,lever_exact]
  exact admissible I

#print axioms admissible
#print axioms model
#print axioms sender
#print axioms sender_spec
end FreeNet.Distributed.Twelve.ShellScale
