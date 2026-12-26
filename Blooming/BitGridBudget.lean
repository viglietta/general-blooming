import BitGridMargin
import SourceEmit

namespace FreeNet.BitGrid
open SaddlePolygon SaddlePolygon.Boundary Complexity ConvexUnfolding
open _root_.Bridge.Controller (field value length_field value_field)
open SectionF.RegisteredListFold (encodeList_length)
noncomputable section

def numericalBits (t : ℕ) := exponent t+1 + cardCost t*(exponent t+2)

theorem card_poly : PolynomialBound cardCost := by
  have c := PolynomialBound.constant
  have i := PolynomialBound.identity
  exact (i.mul (c 10)).add ((((c 2).mul (i.add (c 1))).mul (c 2)).add
    ((i.mul (((c 6).mul i).add (c 4))).mul (c 8)))

theorem max_poly : PolynomialBound maxCost := by
  have c := PolynomialBound.constant
  have i := PolynomialBound.identity
  exact (((c 154).mul (i.add (c 20))).add (c 12)).mul (i.add (c 1))

theorem exponent_poly : PolynomialBound exponent := by
  have c := PolynomialBound.constant
  have line := ((c 150).mul max_poly).add (c 60)
  have pt := ((c 6).mul line).add (c 3)
  exact card_poly.mul ((((c 2000).mul max_poly).add ((c 20).mul pt)).add (c 500))

theorem bits_poly : PolynomialBound numericalBits :=
  (exponent_poly.add (PolynomialBound.constant 1)).add
    (card_poly.mul (exponent_poly.add (PolynomialBound.constant 2)))

theorem bits_mono {t k : ℕ} (h : t ≤ k) : numericalBits t ≤ numericalBits k := by
  unfold numericalBits exponent cardCost coordCost moveCost ptCost lineCost maxCost stepCost
  gcongr

def Compact {I : Type} [Fintype I] (f : I → ℝ) (s : ℕ) : Prop :=
  ∃ (d : Word) (p : I → Word) (neg : I → Bool), 0 < value d ∧
    (∀ i, (value d:ℝ)*f i = if neg i then -(value (p i):ℝ) else (value (p i):ℝ)) ∧
    d.length + (∑ i, ((p i).length + 1)) ≤ s

theorem compact_scene {E F : Type} [Fintype E] [Fintype F] (G : Network E F) (j₀ : F)
    (A : ∀ i : Pin E F, Outline (onLeaf G j₀ i)) (a : E → Bool)
    {k : ℕ} (hk : count E F ≤ k) :
    Compact (scene G j₀ A a) (numericalBits k) := by
  obtain ⟨d,pos,lim,h⟩ := scene_grid G j₀ A a
  choose p small eq using h
  let b := exponent (count E F)
  have key {n : ℕ} (h : n ≤ 2^b) : value (field (b+1) n) = n :=
    value_field _ _ (h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  refine ⟨field (b+1) d,fun i => field (b+1) (p i).natAbs,
    fun i => decide (p i < 0),by rwa [key lim],?_,le_trans ?_ (bits_mono hk)⟩
  · intro i
    have pi : (p i).natAbs ≤ 2^b := by
      exact_mod_cast (show ((p i).natAbs:ℤ) ≤ 2^b by simpa using small i)
    simp only [key lim,key pi,eq,decide_eq_true_eq]
    split
    · next h => norm_cast; simp [abs_of_neg h]
    · next h => simp [abs_of_nonneg (le_of_not_gt h)]
  · simp only [length_field,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (scene_size G j₀ A)) _

theorem count_le (E F : Type) [Fintype E] [Fintype F] :
    count E F ≤ Fintype.card E + Fintype.card F + 8 := by
  let x : L E → E ⊕ Fin 5
    | .x i => .inl i
    | .s => .inr 0
    | .t => .inr 1
    | .u => .inr 2
    | .v => .inr 3
    | .w => .inr 4
  let y : R F → F ⊕ Fin 3
    | .b i => .inl i
    | .g => .inr 0
    | .p => .inr 1
    | .q => .inr 2
  have hx : Function.Injective x := by intro i j; cases i <;> cases j <;> simp [x]
  have hy : Function.Injective y := by intro i j; cases i <;> cases j <;> simp [y]
  have a := Fintype.card_le_of_injective _ hx
  have b := Fintype.card_le_of_injective _ hy
  simp only [Fintype.card_sum,Fintype.card_fin] at a b
  unfold count
  omega

open Source Source.Marked
variable {n : ℕ} (I : SingleCut.Instance n)

theorem table_count :
    BitGrid.count (Edges I) (Gates I) ≤ 16*(Wire.wiring I).length + 8 := by
  have a := encodeList_length (I.problem.variables.map fun i => Wire.startWord I (.inl i))
  have b := encodeList_length ((List.finRange I.problem.cnf.length).map (Wire.blockSpec I))
  have v : I.problem.variables.length = n+2 := by
    simp [SingleCut.Instance.problem,SingleCut.Instance.vars]
  rw [List.length_map,v] at a
  rw [List.length_map,List.length_finRange] at b
  refine (count_le _ _).trans ?_
  rw [edges_card,gates_card,Wire.wiring,pairWords_length]
  omega

def inputBits (m : ℕ) := numericalBits (16*m+8)

theorem input_poly : PolynomialBound inputBits :=
  bits_poly.comp (((PolynomialBound.constant 16).mul PolynomialBound.identity).add
    (PolynomialBound.constant 8))

theorem compact_table (A : ∀ i, Outline (onLeaf (net I) (selector I) i)) :
    Compact (scene (net I) (selector I) A (start I)) (inputBits (Wire.wiring I).length) :=
  compact_scene _ _ _ _ (table_count I)

theorem explicit_table :
    let G := net I
    let j₀ := selector I
    let t := BitGrid.count (Edges I) (Gates I)
    ∃ A : ∀ i, Outline (onLeaf G j₀ i),
      Compact (scene G j₀ A (start I)) (inputBits (Wire.wiring I).length) ∧
      (Root.poly (Edges I) (Gates I)).Margin (margin t) ∧ ∀ i, (A i).Margin (margin t) := by
  let A := fun i => (Boundary.leaf (net I) (selector I) i).choose
  exact ⟨A,compact_table I A,simultaneous_margin _ _ A⟩

end
end FreeNet.BitGrid

#print axioms FreeNet.BitGrid.input_poly
#print axioms FreeNet.BitGrid.compact_table
#print axioms FreeNet.BitGrid.explicit_table
