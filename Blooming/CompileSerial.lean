import CompileWord
import Bridge.EmitFormula

namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding Bridge Bridge.GateInit
open Bridge.Emit (ones range_spec range_fin concat concat_poly concat_spec)
open SectionE.RegisteredPairMaps SectionI.Reg
open LeanCanny LeanCanny.ETR LeanCanny.ETR.Codec LeanCanny.Connectivity

def blocks (count chunk : Word → Word) :=
  concat chunk (fun w => w) (fun w => rangeW (count w))

theorem blocks_poly {count chunk : Word → Word} (n : PolyTime count) (c : PolyTime chunk) :
    PolyTime (blocks count chunk) := concat_poly c polyTime_id (rangeW_polyTime.comp n)

theorem blocks_spec (count chunk : Word → Word) (w : Word) (n : ℕ)
    (h : count w = ones n) (f : Fin n → Word)
    (v : ∀ i : Fin n, chunk (pairWords w (ones i.val)) = f i) :
    blocks count chunk w = (List.finRange n).flatMap f := by
  unfold blocks
  rw [concat_spec _ _ _ _ _ (by rw [h,range_spec]),← range_fin,List.flatMap_map,List.flatMap_map]
  congr 1
  exact funext v

def wrap (w : Word) : Word := [false] ++ w ++ [true]
def beginNode (t : ℕ) := [false] ++ (unary t).toBits
theorem unary_eq (k : ℕ) :
    (unary k).toBits = wrap (List.replicate k [false,true]).flatten := by
  simp [unary,Data.toBits_l,wrap]

def emitUnary := fun w => wrap (blocks (fun x => x) (fun _ => [false,true]) w)
theorem unary_ok (n : ℕ) : emitUnary (ones n) = (unary n).toBits := by
  rw [emitUnary,blocks_spec _ _ _ n rfl (fun _ => [false,true]) (fun _ => rfl),unary_eq]
  simp [List.flatMap_def]

def atBit (w : Word) : Word :=
  if ((firstWord w).drop (secondWord w).length).headD false then [false,false,true,true]
  else [false,true]
theorem bit_poly : PolyTime atBit :=
  cond_poly (drop_poly firstWord_polyTime secondWord_polyTime) (const_poly _) (const_poly _)

def emitNat (w : Word) := wrap (blocks (fun x => ones x.length) atBit w)
theorem nat_ok (n : ℕ) : emitNat n.bits = (natural n).toBits := by
  let f (i : Fin n.bits.length) := (bit (n.bits.get i)).toBits
  have h (i : Fin n.bits.length) : atBit (pairWords n.bits (ones i.val)) = f i := by
    have eq : (n.bits.drop i.val).headD false = n.bits.get i := by
      rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem i.isLt]
      rfl
    rw [atBit,firstWord_pair,secondWord_pair,Emit.ones_length,eq]
    unfold f
    cases n.bits.get i <;> simp [bit,Data.toBits_l]
  rw [emitNat,blocks_spec _ _ _ n.bits.length rfl f h,natural,Data.toBits_l,List.flatMap_def]
  have e : (List.finRange n.bits.length).map f = (n.bits.map bit).map Data.toBits := by
    apply List.ext_get
    · simp
    intro i hi hj
    simp [f]
  rw [e]
  rfl

theorem wrap_poly {f : Word → Word} (h : PolyTime f) : PolyTime (fun w => wrap (f w)) :=
  cat_poly (cat_poly (const_poly _) h) (const_poly _)
theorem unary_poly : PolyTime emitUnary :=
  wrap_poly (blocks_poly polyTime_id (const_poly _))
theorem nat_poly : PolyTime emitNat :=
  wrap_poly (blocks_poly (repeat_poly true polyTime_id) bit_poly)

def integerBits (w : Word) : Word :=
  wrap ((if w.headD false then (unary 1).toBits else (unary 0).toBits) ++ emitNat w.tail)
def token : ℤ → Word
  | .ofNat k => false :: k.bits
  | .negSucc k => true :: k.bits
theorem integer_ok (i : ℤ) : integerBits (token i) = (integer i).toBits := by
  cases i <;> simp only [integerBits,token,List.tail_cons,nat_ok,integer,Data.toBits_l] <;>
    simp [wrap,List.headD]
theorem integer_poly : PolyTime integerBits :=
  wrap_poly (cat_poly (cond_poly polyTime_id (const_poly _) (const_poly _))
    (nat_poly.comp (Emit.tail_poly polyTime_id)))

#print axioms blocks_poly
#print axioms integer_ok
#print axioms integer_poly
#print axioms unary_poly
end FiniteDrawing.Compile.Serial
