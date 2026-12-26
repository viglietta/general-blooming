import BitPhysicalFile

namespace ExplicitFile
open FreeNet.Physical FiniteDrawing.Binary Complexity ConvexUnfolding
open Bridge.Controller (field value length_field value_field)
open FreeNet.Physical.Drawing (decodeFile round_trip)

abbrev Triple := ℚ × ℚ × ℚ
abbrev Entry := Triple × Triple
abbrev Mesh := List (List Entry)

def components (p : Triple) : List ℚ := [p.1,p.2.1,p.2.2]
def scalars (f : Mesh) := f.flatten.flatMap fun e => components e.1 ++ components e.2
def common (f : Mesh) := ((scalars f).map Rat.den).prod
def scaled (d : ℕ) (x : ℚ) : ℤ := x.num * (d / x.den : ℕ)
def literal (a : ℤ) : Formula :=
  .literal (decide (a < 0)) (field (a.natAbs.log2+1) a.natAbs) (field 1 1)
def vec (d : ℕ) (x : Triple) : Vec :=
  (literal (scaled d x.1),literal (scaled d x.2.1),literal (scaled d x.2.2))

def pair (d : ℕ) (e : Entry) : Sample := (vec d e.1,vec d e.2)
def make (f : Mesh) : File := f.map fun row => row.map (pair (common f))

theorem den_pos (l : List ℚ) : 0 < (l.map Rat.den).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simpa using Nat.mul_pos x.den_pos ih

theorem den_dvd {f : Mesh} {x : ℚ} (h : x ∈ scalars f) :
    x.den ∣ common f :=
  List.dvd_prod (List.mem_map_of_mem (f := Rat.den) h)

theorem scaled_value {d : ℕ} {x : ℚ} (h : x.den ∣ d) :
    (scaled d x : ℝ) = (d:ℝ) * (x:ℝ) := by
  have hd : (x.den:ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have eq : ((d/x.den:ℕ):ℝ) * (x.den:ℝ) = d := by
    exact_mod_cast Nat.div_mul_cancel h
  unfold scaled
  rw [Int.cast_mul,Int.cast_natCast,Rat.cast_def]
  rw [← eq]
  field_simp

theorem literal_eval (a : ℤ) : (literal a).eval = (a:ℝ) := by
  unfold literal
  rw [Formula.eval,value_field _ _ Nat.lt_log2_self,value_field _ _ (by decide)]
  have e : (a.natAbs:ℝ) = |(a:ℝ)| := by simp
  by_cases h : a < 0
  · simp [h,e,abs_of_neg (show (a:ℝ) < 0 by exact_mod_cast h)]
  · simp [h,e,abs_of_nonneg (show (0:ℝ) ≤ a by exact_mod_cast le_of_not_gt h)]

noncomputable def realVec (d : ℕ) (x : Triple) : SaddleShell.Point :=
  ((d:ℝ)*x.1,(d:ℝ)*x.2.1,(d:ℝ)*x.2.2)

theorem vec_eval {f : Mesh} {x : Triple} (h : ∀ i ∈ components x, i ∈ scalars f) :
    point (vec (common f) x) = realVec (common f) x := by
  simp only [vec,point,literal_eval,realVec]
  exact Prod.ext (scaled_value (den_dvd (h _ (by simp [components]))))
    (Prod.ext (scaled_value (den_dvd (h _ (by simp [components]))))
      (scaled_value (den_dvd (h _ (by simp [components])))))

theorem member {f : Mesh} {r : List Entry} {e : Entry} (hr : r ∈ f) (he : e ∈ r) :
    ∀ x ∈ components e.1 ++ components e.2, x ∈ scalars f := by
  intro x hx
  exact List.mem_flatMap.mpr ⟨e,List.mem_flatten.mpr ⟨r,hr,he⟩,hx⟩

theorem writer (f : Mesh) :
    0 < common f ∧ decodeFile (code (make f)) = some (make f) ∧ depthBound 0 (make f) ∧
    (make f).map (List.map coords) =
      f.map (List.map fun e => (realVec (common f) e.1,realVec (common f) e.2)) := by
  refine ⟨den_pos _,round_trip _,?_,?_⟩
  · intro r hr e he
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
    exact ⟨⟨le_rfl,le_rfl,le_rfl⟩,⟨le_rfl,le_rfl,le_rfl⟩⟩
  · rw [make,List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply,List.map_map]
    apply List.map_congr_left
    intro e he
    have m := member hr he
    exact Prod.ext (vec_eval (fun _ h => m _ (List.mem_append_left _ h)))
      (vec_eval (fun _ h => m _ (List.mem_append_right _ h)))

theorem den_bound {l : List ℚ} {b : ℕ} (h : ∀ x ∈ l, x.den ≤ 2^b) :
    (l.map Rat.den).prod ≤ 2^(b*l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.mul_succ,pow_add]
    rw [Nat.mul_comm _ (2^b)]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

def fits (f : Mesh) (b : ℕ) :=
  ∀ x ∈ scalars f, x.num.natAbs ≤ 2^b ∧ x.den ≤ 2^b

def bits (f : Mesh) (b : ℕ) := b + b * (scalars f).length + 1

theorem scaled_bound {f : Mesh} {b : ℕ} (h : fits f b) {x : ℚ} (hx : x ∈ scalars f) :
    (scaled (common f) x).natAbs < 2^bits f b := by
  unfold scaled bits
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  have hd : common f ≤ 2^(b*(scalars f).length) := den_bound fun y hy => (h y hy).2
  refine lt_of_le_of_lt (Nat.mul_le_mul (h x hx).1
    ((Nat.div_le_self _ _).trans hd)) ?_
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem lit_bits {a : ℤ} {k : ℕ} (hk : 0 < k) (h : a.natAbs < 2^k) :
    (literal a).code.length ≤ 2*k+4 := by
  have u : a.natAbs.log2 < k := by
    by_cases e : a.natAbs = 0
    · simpa [e] using hk
    exact (Nat.log2_lt e).mpr h
  simp only [literal,Formula.code,List.length_cons,pairWords_length,length_field]
  omega

theorem vlength {f : Mesh} {b : ℕ} {x : Triple} (h : fits f b)
    (hx : ∀ i ∈ components x, i ∈ scalars f) :
    (encodeVec (vec (common f) x)).length ≤ 5*(2*bits f b+4)+2 := by
  have t (u) (hu : u ∈ components x) :=
    lit_bits (show 0 < bits f b by unfold bits; omega) (scaled_bound h (hx u hu))
  have a := t x.1 (by simp [components])
  have b₁ := t x.2.1 (by simp [components])
  have c := t x.2.2 (by simp [components])
  simp only [encodeVec,vec,pairWords_length]
  omega

theorem file_bound {f : Mesh} {b m : ℕ} (h : fits f b)
    (rows : ∀ r ∈ f, r.length ≤ m) :
    (code (make f)).length ≤
      f.length * (2*(m * (2*(15*(2*bits f b+4)+7)+1))+1) := by
  unfold FiniteDrawing.Binary.code
  have fl : (make f).length = f.length := by simp [make]
  rw [← fl]
  apply pack_bound
  intro rr givenRow
  unfold make at givenRow
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp givenRow
  refine (pack_bound encodeSample _ (k:=15*(2*bits f b+4)+7) ?_).trans
    (Nat.mul_le_mul_right _ (by rw [List.length_map]; exact rows r hr))
  intro s hs
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
  have sub := member hr he
  have a := vlength (x:=e.1) h (fun _ he => sub _ (List.mem_append_left _ he))
  have c := vlength (x:=e.2) h (fun _ he => sub _ (List.mem_append_right _ he))
  simp only [encodeSample,pair,pairWords_length]
  omega

#print axioms file_bound

#print axioms writer
end ExplicitFile
