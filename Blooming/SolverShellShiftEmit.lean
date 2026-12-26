import SolverShellShiftModel

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open Filter Real Complexity ConvexUnfolding Bridge.GateInit
open Bridge.Emit (ones ones_length)
open FiniteDrawing.Compile (unary_product)
open FiniteDrawing.Compile.Indexed (ones_add)
open SaddleShell.DividerMotion
open Physical (Formula)
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

namespace Code

def dyad (k : ℕ) : Formula := .literal false [true] (powWord k)
def one : Formula := .literal false [true] [true]
def two : Formula := .literal false [false,true] [true]
def square (k : ℕ) : Formula := .node (true,true,false) (dyad k) one
def den (k : ℕ) : Formula := .node (false,false,false) one (square k)
def cosine (k : ℕ) : Formula :=
  .node (false,true,true) (.node (false,false,true) one (square k)) (den k)
def sine (k : ℕ) : Formula :=
  .node (false,true,true) (.node (false,true,false) two (dyad k)) (den k)
def thickness (k d : ℕ) : Formula := dyad (ShiftChain.exponent k d)

theorem dyad_exact (k : ℕ) : (dyad k).eval = tiny k := by
  rw [dyad,Formula.eval,powWord_value]
  simp [Bridge.Controller.value,tiny]

theorem one_exact : one.eval = 1 := by
  simp [one,Formula.eval,Bridge.Controller.value]

theorem two_exact : two.eval = 2 := by
  norm_num [two,Formula.eval,Bridge.Controller.value]

theorem cosine_exact (k : ℕ) : (cosine k).eval = cos (bend k) := by
  rw [(bend_pair k).1]
  change (one.eval - (dyad k).eval^2) / (one.eval + (dyad k).eval^2) = _
  rw [one_exact,dyad_exact]

theorem sine_exact (k : ℕ) : (sine k).eval = sin (bend k) := by
  rw [(bend_pair k).2]
  change two.eval * (dyad k).eval / (one.eval + (dyad k).eval^2) = _
  rw [one_exact,two_exact,dyad_exact]

theorem thickness_exact (k d : ℕ) : (thickness k d).eval = skin k d :=
  dyad_exact _

def Unary (f : Word → ℕ) : Prop := PolyTime (fun w => ones (f w))
def Written (f : Word → Formula) : Prop := PolyTime (fun w => (f w).code)

theorem Unary.const (a : ℕ) : Unary (fun _ => a) := const_poly _
theorem Unary.length : Unary List.length := repeat_poly true polyTime_id
theorem Unary.add {f g : Word → ℕ} (a : Unary f) (b : Unary g) :
    Unary (fun w => f w + g w) :=
  polyTime_congr (fun _ => ones_add _ _) (cat_poly a b)

theorem Unary.mul {f g : Word → ℕ} (a : Unary f) (b : Unary g) :
    Unary (fun w => f w * g w) := unary_product (f:=f) (g:=g) a b

theorem Unary.bound_plus_one : Unary (fun w => cap w.length + 1) := by
  unfold cap
  exact (((Unary.const 20).mul (Unary.length.add (Unary.const 40))).add (Unary.const 65)).add (Unary.const 1)

theorem Unary.product_cost {k d : Word → ℕ} (a : Unary k) (b : Unary d) :
    Unary (fun w => ShiftChain.exponent (k w) (d w)) :=
  (Unary.const 8).add (((Unary.const 3).add a).mul (b.add (Unary.const 1)))

theorem Written.const (v : Formula) : Written (fun _ => v) := const_poly _

theorem Written.node (o : Physical.Op) {f g : Word → Formula} (a : Written f) (b : Written g) :
    Written (fun w => Formula.node o (f w) (g w)) :=
  cat_poly (const_poly [true,o.1,o.2.1,o.2.2]) (pair_poly a b)

variable {k d : Word → ℕ}

theorem dyad_cost (a : Unary k) : Written (fun w => dyad (k w)) := by
  have p : PolyTime (fun w => powWord (k w)) := by
    apply polyTime_congr _ (cat_poly (repeat_poly false a) (const_poly [true]))
    intro w
    simp only [ones_length,powWord]
  exact cat_poly (const_poly [false,false]) (pair_poly (const_poly [true]) p)

theorem square_cost (a : Unary k) : Written (fun w => square (k w)) :=
  Written.node (true,true,false) (dyad_cost a) (Written.const one)

theorem den_cost (a : Unary k) : Written (fun w => den (k w)) :=
  Written.node (false,false,false) (Written.const one) (square_cost a)

theorem cosine_cost (a : Unary k) : Written (fun w => cosine (k w)) :=
  Written.node (false,true,true)
    (Written.node (false,false,true) (Written.const one) (square_cost a)) (den_cost a)

theorem sine_cost (a : Unary k) : Written (fun w => sine (k w)) :=
  Written.node (false,true,true)
    (Written.node (false,true,false) (Written.const two) (dyad_cost a)) (den_cost a)

theorem thickness_cost (a : Unary k) (b : Unary d) :
    Written (fun w => thickness (k w) (d w)) :=
  dyad_cost (a.product_cost b)

def packet (k : Word → ℕ) (w : Word) : Word :=
  pairWords (parameters w)
    (pairWords (cosine (k w)).code
      (pairWords (sine (k w)).code (thickness (k w) (cap w.length + 1)).code))

theorem packet_cost (a : Unary k) : PolyTime (packet k) :=
  pair_poly (pair_poly front_cost lever_cost)
    (pair_poly (cosine_cost a) (pair_poly (sine_cost a) (thickness_cost a Unary.bound_plus_one)))

theorem send (a : Unary k) : PolyTime (fun w => packet k (Source.Wire.writer w)) :=
  polyTime_comp (g:=packet k) (f:=Source.Wire.writer) (packet_cost a) Source.Wire.writer_poly

theorem eventual_packet {n : ℕ} {I : SingleCut.Instance n} (Z : Scheme I) :
    let w := Source.Wire.writer (Bridge.NCLWord.encode I)
    ∀ᶠ k in Filter.atTop, ∃ B : Model I, B.Z = Z ∧
      B.r = (frontLiteral w).eval ∧ B.D = (leverLiteral w).eval ∧
      cos B.σ = (cosine k).eval ∧ sin B.σ = (sine k).eval ∧
      B.μ = (thickness k (cap w.length + 1)).eval ∧ B.Faithful ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse := by
  dsimp only
  rw [Source.Wire.writer_spec,front_exact,lever_exact]
  filter_upwards [eventual_model Z] with k h
  obtain ⟨B,z,x,y,b,m,_,q,t⟩ := h
  refine ⟨B,z,x,y,?_,?_,?_,q,t⟩
  · rw [b,cosine_exact]
  · rw [b,sine_exact]
  · exact m.trans (thickness_exact _ _).symm

#print axioms send
#print axioms eventual_packet
end Code
end FreeNet.Distributed.Twelve.ShellScale
