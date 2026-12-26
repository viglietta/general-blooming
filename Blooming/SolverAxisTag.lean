import SolverAxisAtlas
import SolverCatalog

namespace Bridge.Workspace.Param
open Complexity FiniteDrawing.FiniteZero.Thom
open Emit (ones)
noncomputable section

def tagBound (n N : ℕ) := SignHash.width N ^ n

theorem width_pos (a : ℕ) : 0 < SignHash.width a := Nat.succ_pos _

theorem width_mono {a b : ℕ} (le : a ≤ b) : SignHash.width a ≤ SignHash.width b := by
  have e := Nat.mul_le_mul_left 2 le
  have bits : SignHash.bits a ≤ SignHash.bits b :=
    Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul e le) le)
  have limit : SignHash.limit a ≤ SignHash.limit b :=
    Nat.succ_le_succ (Nat.mul_le_mul_left _ bits)
  exact Nat.succ_le_succ (Nat.mul_le_mul e limit)

theorem tagBound_pos (n N : ℕ) : 0 < tagBound n N := pow_pos (width_pos N) n

theorem tagBound_bits {n N w : ℕ} (le : N ≤ 2^w) : tagBound n N ≤ 2^((4*w+4)*n) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (label_space_bound le) n

section Code
variable {n : ℕ}

def tagDigits {d : Fin n → ℕ} (u : Tags d) (j : ℕ) :=
  if h : j < n then (u ⟨j,h⟩).val else 0

theorem tagDigits_lt (M N : ℕ) (g : Fin n → Polar.Table) (u : Tags (degrees M N g)) :
    ∀ j < n, tagDigits u j < SignHash.width N := by
  intro j hj
  rw [tagDigits,dite_eq_left hj]
  exact (u ⟨j,hj⟩).isLt.trans_le (width_mono (ScaleFamily.d_le _ _ _))

def packTag (M N : ℕ) (g : Fin n → Polar.Table) (u : Tags (degrees M N g)) :
    Fin (tagBound n N) :=
  ⟨Radix.pack (SignHash.width N) n (tagDigits u),
    Radix.pack_lt _ _ _ (width_pos N) (tagDigits_lt M N g u)⟩

def unpackTag (M N : ℕ) (g : Fin n → Polar.Table) (v : ℕ) : Tags (degrees M N g) :=
  fun i => ⟨Radix.get (SignHash.width N) v i.val % SignHash.width (degrees M N g i),
    Nat.mod_lt _ (width_pos _)⟩

@[simp] theorem unpack_packTag (M N : ℕ) (g : Fin n → Polar.Table) (u : Tags (degrees M N g)) :
    unpackTag M N g (packTag M N g u).val = u := by
  funext i
  apply Fin.ext
  change Radix.get (SignHash.width N) (Radix.pack (SignHash.width N) n (tagDigits u))
    i.val % SignHash.width (degrees M N g i) = (u i).val
  rw [Radix.get_pack _ _ _ (width_pos N) (tagDigits_lt M N g u) _ i.isLt,
    tagDigits,dite_eq_left i.isLt,Fin.eta,Nat.mod_eq_of_lt (u i).isLt]

theorem packTag_injective (M N : ℕ) (g : Fin n → Polar.Table) :
    Function.Injective (packTag M N g) := by
  intro u v e
  simpa using congrArg (fun z => unpackTag M N g z.val) e

theorem unpackTag_surjective (M N : ℕ) (g : Fin n → Polar.Table) :
    Function.Surjective (fun z : Fin (tagBound n N) => unpackTag M N g z.val) :=
  fun u => ⟨packTag M N g u,unpack_packTag M N g u⟩
end Code

variable {X : Type} {s : X → Word} {n M N v : X → ℕ}
    {g : ∀ x, Fin (n x) → Polar.Table}

theorem tagBound_space (hn : Space s (fun x => ones (n x))) (hN : Short s N) :
    Short s (fun x => tagBound (n x) (N x)) :=
  (width_space hN).radixPow hn

theorem degrees_space {i : ∀ x, Fin (n x)} (hM : Short s M) (hN : Short s N)
    (hg : AxisAccess s g) (hi : Short s (fun x => (i x).val)) :
    Short s (fun x => degrees (M x) (N x) (g x) (i x)) :=
  ScaleFamily.d_space (g:=fun x => g x (i x)) hM hN (hg id i (Space.id s) hi)

theorem unpackTag_space {i : ∀ x, Fin (n x)} (hM : Short s M) (hN : Short s N)
    (hg : AxisAccess s g) (hv : Short s v) (hi : Short s (fun x => (i x).val)) :
    Short s (fun x => (unpackTag (M x) (N x) (g x) (v x) (i x)).val) :=
  ((width_space hN).radixGet hv hi).rem (width_space (degrees_space (i:=i) hM hN hg hi))

def TagAccess (s : X → Word) {D : ∀ x, Fin (n x) → ℕ} (u : ∀ x, Tags (D x)) : Prop :=
  ∀ {Y : Type} {t : Y → Word} (x : Y → X) (i : ∀ y, Fin (n (x y))),
    Space t (fun y => s (x y)) → Short t (fun y => (i y).val) →
      Short t (fun y => (u (x y) (i y)).val)

theorem tag_access (hM : Short s M) (hN : Short s N) (hg : AxisAccess s g) (hv : Short s v) :
    TagAccess s (fun x => unpackTag (M x) (N x) (g x) (v x)) := by
  intro Y t x i ctx hi
  have hd := ScaleFamily.d_space (g:=fun y => g (x y) (i y)) (hM.lift x ctx)
    (hN.lift x ctx) (hg x i ctx hi)
  exact (((width_space hN).lift x ctx).radixGet (hv.lift x ctx) hi).rem (width_space hd)

theorem packTag_space {u : ∀ x, Tags (degrees (M x) (N x) (g x))}
    (hn : Space s (fun x => ones (n x))) (hN : Short s N) (hu : TagAccess s u) :
    Short s (fun x => (packTag (M x) (N x) (g x) (u x)).val) := by
  apply (width_space hN).pack (p:=fun x => tagDigits (u x)) hn _
    (fun _ => width_pos _) (fun _ => tagDigits_lt _ _ _ _)
  intro Y t x j ctx hj
  let valid (y : Y) := j y < n (x y)
  let i (y : Subtype valid) : Fin (n (x y.val)) := ⟨j y.val,y.property⟩
  have h := hu (fun y : Subtype valid => x y.val) i (ctx.pull Subtype.val) (hj.pull Subtype.val)
  exact Short.whenTrue (p:=fun y => j y < n (x y))
    (hj.lt_bit ((Short.ofUnary hn).lift x ctx)) h

#print axioms packTag_injective
#print axioms unpackTag_surjective
#print axioms packTag_space
#print axioms unpackTag_space
#print axioms tagBound_space
end
end Bridge.Workspace.Param
