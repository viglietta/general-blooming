import SolverTriangularSerialPhase

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

open Bridge DividerTree
open ConvexUnfolding.SectionI.Reg3 (encodeList_append)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

def arm (p : ℕ) : List Word :=
  (List.range ((p+1)/2)).map (fun j => supportWord (2*j+1+(p-1)%2))

private theorem arm_eq (b : Bool) (i : ℕ) :
    arm (2*i+1+b.toNat) =
      (List.range (i+1)).map (fun j => supportWord (2*j+1+b.toNat)) := by
  have t : b.toNat ≤ 1 := by cases b <;> decide
  rw [arm,show (2*i+1+b.toNat+1)/2 = i+1 by omega,
    show (2*i+1+b.toNat-1)%2 = b.toNat by omega]

private theorem arm_step {m} (b : Bool) (i : Fin m) :
    arm (DividerTree.phase (some (b,i))) =
      arm (DividerTree.phase (DividerSpine.before b i)) ++ [supportWord (DividerTree.phase (some (b,i)))] := by
  rw [DividerTree.phase,arm_eq,List.range_succ,List.map_append,List.map_singleton]
  unfold DividerSpine.before
  split
  · rename_i h
    rw [h]
    norm_num [arm,DividerTree.phase]
  · rename_i h
    rw [DividerTree.phase,arm_eq]
    simp only [Nat.sub_add_cancel (show 1 ≤ i.val by omega)]

variable {m : ℕ} {K : SingleCut.Instance m}

theorem arm_steps (Z : Scheme K) (u : Support (groups K)) :
    (Paired.steps Z (.inl u)).map code = (arm (DividerTree.phase u)).reverse := by
  rcases u with _|⟨b,i⟩
  · change (Z.walk [] List.cons (Scheme.root K)).map code = _
    rw [Z.walk_root]
    norm_num [arm,DividerTree.phase]
  · have h : Z.link (.inl (DividerSpine.before b i)) (.inl (some (b,i))) := ⟨b,i,rfl,rfl⟩
    rw [show Paired.steps Z (.inl (some (b,i))) =
      .inl (some (b,i)) :: Paired.steps Z (.inl (DividerSpine.before b i)) from Z.walk_edge _ _ h]
    rw [List.map_cons,arm_steps Z (DividerSpine.before b i),arm_step,List.reverse_append,
      supportWord_eq K (some (b,i))]
    rfl
termination_by supportDepth u
decreasing_by
  unfold DividerSpine.before
  split <;> simp [supportDepth]
  omega

theorem blade_steps (Z : Scheme K) (v : Blade K) :
    (Paired.steps Z (.inr v)).map code =
      code (Sum.inr (α:=Support (groups K)) v) :: (arm (DividerTree.phase (Z.D.mount v))).reverse := by
  have h : Z.link (.inl (Z.D.mount v)) (.inr v) := rfl
  rw [show Paired.steps Z (.inr v) = .inr v :: Paired.steps Z (.inl (Z.D.mount v))
    from Z.walk_edge _ _ h,List.map_cons,arm_steps]

private theorem reverse_range (d : ℕ) (f : ℕ → Word) :
    (List.range d).map (fun j => f (d - 1 - j)) = ((List.range d).map f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h k
    simp [List.getElem_reverse]

private theorem range_cost {d : Ω → ℕ} (h : Count s d)
    (f : Ω → ℕ → Word)
    (u : Computes (Scalar.indexed s) (fun y => f y.1 y.2)) :
    Computes s (fun x => encodeList ((List.range (d x)).map (f x))) :=
  encodeMap (A:=fun _ => ℕ) (c:=fun _ => ones) (l:=fun x => List.range (d x))
    f ((h.map ConvexUnfolding.SectionI.Reg.rangeW_polyTime).change fun x => range_spec (d x)) u

theorem armCost {p : Ω → ℕ} (h : Count s p) :
    Computes s (fun x => encodeList (arm (p x))) ∧
    Computes s (fun x => encodeList (arm (p x)).reverse) := by
  have d := Count.half (Count.add h (Count.const s 1))
  have b := (Count.parity (Count.sub h (Count.const s 1))).weaken (A:=fun _ => ℕ)
    (fun _ => ones)
  have u (j : (Σ _ : Ω, ℕ) → ℕ) (a : Count (Scalar.indexed s) j) :=
    supportCost (Count.add (Count.add (Count.mul (Count.const _ 2) a) (Count.const _ 1)) b)
  have v := Count.index s
  have t := Count.sub ((Count.sub d (Count.const s 1)).weaken (A:=fun _ => ℕ)
    (fun _ => ones)) v
  refine ⟨range_cost d (fun x i => supportWord (2*i+1+(p x-1)%2)) (u _ v),?_⟩
  apply (range_cost d (fun x i =>
    supportWord (2*((p x+1)/2-1-i)+1+(p x-1)%2)) (u _ t)).change
  intro x
  exact congrArg encodeList (reverse_range ((p x+1)/2)
    (fun j => supportWord (2*j+1+(p x-1)%2)))

#print axioms arm_steps
#print axioms armCost
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
