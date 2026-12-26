import BoundedFold
import RatComputeGeometry
import DevelopMesh

namespace PairedInteger
open Complexity ConvexUnfolding ExplicitFile
open FreeNet.BitGrid SaddleMount ExplicitNormal EffectivePlane
open FiniteDrawing.Binary (pack)
open SectionF.RegisteredListFold (encodeList encodeList_length)
open FiniteDrawing.Compile.Serial (Computes)
variable {k : ℕ}

theorem below {x : ℕ} (h : (digits x).length ≤ k) : x ≤ 2^k := by
  have b := Bridge.Controller.value_bound (digits x)
  rw [Bridge.GateInit.conv,digits_value] at b
  exact b.le.trans (Nat.pow_le_pow_right (by decide) h)

theorem digits_length {x : ℕ} (h : x ≤ 2^k) : (digits x).length ≤ k+1 := by
  rw [digits,Bridge.Controller.length_field]
  by_cases z : x = 0
  · simp [z]
  have b : x < 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
  exact (Nat.log2_lt z).mpr b

theorem q_height {x : ℚ} (h : (qcode x).length ≤ k) : Height k (x:ℝ) := by
  simp only [qcode,pairWords_length,List.length_cons,List.length_nil] at h
  have a := below (x:=x.num.natAbs) (k:=k) (by omega)
  have b := below (x:=x.den) (k:=k) (by omega)
  refine ⟨x.num,x.den,by exact_mod_cast x.den_ne_zero,?_,?_,?_⟩
  · have : (x.num.natAbs : ℤ) ≤ 2^k := by exact_mod_cast a
    simpa using this
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast b
  · rw [Rat.cast_def]
    have hd : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    push_cast
    field_simp

theorem q_length {x : ℚ} (h : Height k (x:ℝ)) : (qcode x).length ≤ 3*k+7 := by
  obtain ⟨a,b⟩ := reduced h
  have p := digits_length a
  have q := digits_length b
  simp only [qcode,pairWords_length,List.length_cons,List.length_nil]
  omega

theorem v_height {x : V} (h : (vcode x).length ≤ k) : Bound k x := by
  simp only [vcode,pairWords_length] at h
  exact ⟨q_height (by omega),q_height (by omega),q_height (by omega)⟩

theorem v_length {x : V} (h : Bound k x) : (vcode x).length ≤ 15*k+37 := by
  have a := q_length h.1
  have b := q_length h.2.1
  have c := q_length h.2.2
  simp only [vcode,pairWords_length]
  omega

theorem plane_height {x : Plane} (h : (planeCode x).length ≤ k) : planeBound k x := by
  simp only [planeCode,pairWords_length] at h
  exact ⟨v_height (by omega),q_height (by omega)⟩

theorem plane_length {x : Plane} (h : planeBound k x) : (planeCode x).length ≤ 33*k+82 := by
  have a := v_length h.1
  have b := q_length h.2
  simp only [planeCode,pairWords_length]
  omega

theorem tail_limit {A : Type} (f : A → Word) (xs ys : List A)
    (h : (pack f (xs ++ ys)).length ≤ k) :
    xs.length ≤ k ∧ ∀ a ∈ xs, (f a).length ≤ k := by
  rw [pack,List.map_append,concat,List.length_append] at h
  have b : (encodeList (xs.map f)).length ≤ k := by omega
  have c := encodeList_length (xs.map f)
  rw [List.length_map] at c
  refine ⟨c.trans b,?_⟩
  clear h c
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,encodeList,pairWords_length] at b
    intro a ha
    rcases List.mem_cons.mp ha with rfl|r
    · omega
    exact ih (by omega) _ r

#print axioms plane_length
end PairedInteger
