import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation

namespace FreeNet.Distributed.DividerTree
open Relation
open scoped Classical
noncomputable section

abbrev Support (q : ℕ) := Option (Bool × Fin q)
abbrev Panel (q : ℕ) (B : Type) := Support q ⊕ B

structure Layout (q : ℕ) (B T : Type) where
  mount : B → Support q
  owner : T → Panel q B
  bridge : T
  atHub : owner bridge = .inl none
  split : T → Bool

variable {q : ℕ} {B T : Type}

def supportDepth : Support q → ℕ
  | none => 0
  | some (_,i) => i.val+1

theorem support_bound (p : Support q) : supportDepth p ≤ q := by
  rcases p with _|⟨_,i⟩
  · exact Nat.zero_le _
  · exact i.isLt

namespace Layout
variable (D : Layout q B T)

abbrev Face := (Bool × Panel q B) ⊕ (T ⊕ {t // D.split t = true})

def base (rear : Bool) (p : Panel q B) : D.Face := .inl (rear,p)
def strip (t : T) : D.Face := .inr (.inl t)
def tip (t : {t // D.split t = true}) : D.Face := .inr (.inr t)
def hub (rear : Bool) := D.base rear (.inl none)
def group (rear side : Bool) (i : Fin q) := D.base rear (.inl (some (side,i)))
def blade (rear : Bool) (b : B) := D.base rear (.inr b)
def root := D.hub false
def farEnd : D.Face :=
  if h : D.split D.bridge = true then D.tip ⟨D.bridge,h⟩ else D.strip D.bridge

inductive Keeps : D.Face → D.Face → Prop
  | first (rear side : Bool) (i : Fin q) (h : i.val = 0) :
      Keeps (D.group rear side i) (D.hub rear)
  | next (rear side : Bool) (i j : Fin q) (h : i.val = j.val+1) :
      Keeps (D.group rear side i) (D.group rear side j)
  | attach (rear : Bool) (b : B) :
      Keeps (D.blade rear b) (D.base rear (.inl (D.mount b)))
  | rim (t : T) : Keeps (D.strip t) (D.base false (D.owner t))
  | diagonal (t : {t // D.split t = true}) : Keeps (D.tip t) (D.strip t.val)
  | bridge : Keeps (D.hub true) D.farEnd

def Adj (x y : D.Face) : Prop := D.Keeps x y ∨ D.Keeps y x

def panelDepth : Panel q B → ℕ
  | .inl p => supportDepth p
  | .inr b => supportDepth (D.mount b)+1

def depth : D.Face → ℕ
  | .inl (rear,p) => D.panelDepth p + (if rear then 2+(D.split D.bridge).toNat else 0)
  | .inr (.inl t) => D.panelDepth (D.owner t)+1
  | .inr (.inr t) => D.panelDepth (D.owner t.val)+2

def parent : D.Face → D.Face
  | .inl (false,.inl none) => D.root
  | .inl (true,.inl none) => D.farEnd
  | .inl (rear,.inl (some (side,i))) =>
      if i.val = 0 then D.hub rear else D.group rear side ⟨i.val-1,by omega⟩
  | .inl (rear,.inr b) => D.base rear (.inl (D.mount b))
  | .inr (.inl t) => D.base false (D.owner t)
  | .inr (.inr t) => D.strip t.val

theorem far_depth : D.depth D.farEnd = 1+(D.split D.bridge).toNat := by
  cases e : D.split D.bridge <;>
    simp [farEnd,e,tip,strip,depth,D.atHub,panelDepth,supportDepth]

theorem depth_root : D.depth D.root = 0 := rfl

theorem depth_bound (x : D.Face) : D.depth x ≤ q+4 := by
  have bound : ∀ p, D.panelDepth p ≤ q+1 := by
    rintro (p|b)
    · exact (support_bound p).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (support_bound _)
  rcases x with ⟨r,p⟩|(t|t)
  · have hp := bound p
    cases r <;> cases e : D.split D.bridge <;> simp [depth,e] <;> omega
  · have := bound (D.owner t)
    simp only [depth]
    omega
  · have := bound (D.owner t.val)
    simp only [depth]
    omega

theorem parent_eq {x y : D.Face} (h : D.Keeps x y) : D.parent x = y := by
  cases h with
  | first _ _ _ h => simp [parent,group,base,h]
  | next r s i j h =>
    have nz : i.val ≠ 0 := by omega
    have e : (⟨i.val-1,by omega⟩ : Fin q) = j := Fin.ext (by simp; omega)
    simp only [group,base,parent,ite_eq_right nz]
    rw [e]
  | attach r _ => cases r <;> rfl
  | _ => rfl

theorem down {x y : D.Face} (h : D.Keeps x y) : D.depth x = D.depth y + 1 := by
  cases h with
  | first _ _ _ h => simp [depth,group,base,hub,panelDepth,supportDepth,h]; omega
  | next _ _ _ _ h => simp [depth,group,base,panelDepth,supportDepth,h]; omega
  | attach => simp [depth,blade,base,panelDepth]; omega
  | rim => rfl
  | diagonal => rfl
  | bridge => rw [far_depth]; simp [depth,hub,base,panelDepth,supportDepth]; omega

theorem outgoing {x : D.Face} (h : x ≠ D.root) : D.Keeps x (D.parent x) := by
  rcases x with ⟨r,(_|b)⟩|(t|t)
  · rename_i p
    rcases p with _|⟨s,i⟩
    · cases r
      · exact (h rfl).elim
      · exact .bridge
    · simp only [parent]
      split
      · exact .first _ _ _ (by assumption)
      · exact .next _ _ _ _ (by simp; omega)
  · cases r <;> exact .attach _ b
  · exact .rim t
  · exact .diagonal t

theorem keeps_iff (x y : D.Face) : D.Keeps x y ↔ x ≠ D.root ∧ D.parent x = y := by
  constructor
  · intro h
    have hd := D.down h
    exact ⟨by rintro rfl; rw [depth_root] at hd; omega,D.parent_eq h⟩
  · rintro ⟨h,rfl⟩
    exact D.outgoing h

theorem rooted (x : D.Face) : ReflTransGen D.Adj x D.root := by
  suffices ∀ n, ∀ y, D.depth y ≤ n → ReflTransGen D.Adj y D.root from
    this _ x (le_refl _)
  intro n
  induction n with
  | zero =>
    intro y hy
    by_cases e : y = D.root
    · rw [e]
    have := D.down (D.outgoing e)
    omega
  | succ n ih =>
    intro y hy
    by_cases e : y = D.root
    · rw [e]
    have h := D.outgoing e
    have := D.down h
    exact .head (.inl h) (ih _ (by omega))

theorem connected (x y : D.Face) : ReflTransGen D.Adj x y := by
  have reverse : ∀ a b, ReflTransGen D.Adj a b → ReflTransGen D.Adj b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ g ih => exact .head (Or.symm g) ih
  exact (D.rooted x).trans (reverse _ _ (D.rooted y))

theorem lower_parent {x y : D.Face} (h : D.Adj x y) (hy : D.depth y ≤ D.depth x) :
    D.parent x = y := by
  rcases h with h|h
  · exact D.parent_eq h
  · have := D.down h
    omega

theorem loopless (x : D.Face) : ¬ D.Adj x x := by
  rintro (h|h) <;> have := D.down h <;> omega

theorem acyclic (n : ℕ) (hn : 3 ≤ n) (f : ℕ → D.Face)
    (steps : ∀ i < n, D.Adj (f i) (f (i+1))) (closes : f n = f 0) :
    ∃ j < n, ∃ k < n, j ≠ k ∧ f j = f k := by
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image (Finset.range n)
    (fun k => D.depth (f k)) ⟨0,Finset.mem_range.mpr (by omega)⟩
  have ilt := Finset.mem_range.mp hi
  let j := if i = 0 then n-1 else i-1
  let k := if i+1 = n then 0 else i+1
  have jl : j < n := by unfold j; split <;> omega
  have kl : k < n := by unfold k; split <;> omega
  have ne : j ≠ k := by unfold j k; split <;> split <;> omega
  have sj : D.Adj (f j) (f i) := by
    unfold j
    split
    · subst i
      rw [← closes]
      have h := steps (n-1) jl
      rwa [show n-1+1 = n by omega] at h
    · have h := steps (i-1) (by omega)
      rwa [show i-1+1 = i by omega] at h
  have sk : D.Adj (f i) (f k) := by
    have h := steps i ilt
    unfold k
    split
    · rename_i he
      rwa [he,closes] at h
    · exact h
  have hj := D.lower_parent (Or.symm sj) (top j (Finset.mem_range.mpr jl))
  have hk := D.lower_parent sk (top k (Finset.mem_range.mpr kl))
  exact ⟨j,jl,k,kl,ne,hj.symm.trans hk⟩

theorem backtrack (f : ℕ → D.Face) (steps : ∀ n, D.Adj (f n) (f (n+1))) :
    ∃ n, f n = f (n+2) := by
  let d := fun i => D.depth (f i)
  have up : ∃ i, d i < d (i+1) := by
    by_contra! h
    have down : ∀ i, d i = d (i+1)+1 := by
      intro i
      rcases steps i with g|g
      · exact D.down g
      · have hh : d (i+1) = d i+1 := D.down g
        have := h i
        omega
    have iter (i) : d i + i = d 0 := by
      induction i with
      | zero => rfl
      | succ i ih => have := down i; omega
    have := iter (d 0+1)
    omega
  obtain ⟨i,hi⟩ := up
  by_contra! no
  have next (k) (hk : d k < d (k+1)) : d (k+1) < d (k+2) := by
    by_contra! h
    have e := D.lower_parent (Or.symm (steps k)) hk.le
    exact no k (e.symm.trans (D.lower_parent (steps (k+1)) h))
  have iter (k : ℕ) : d (i+k) < d (i+k+1) ∧ k ≤ d (i+k) := by
    induction k with
    | zero => exact ⟨hi,Nat.zero_le _⟩
    | succ k ih => exact ⟨next _ ih.1,by rw [← Nat.add_assoc]; omega⟩
  have lower := (iter (q+5)).2
  have upper : d (i+(q+5)) ≤ q+4 := D.depth_bound _
  omega

structure IsTree : Prop where
  symm : ∀ {x y}, D.Adj x y → D.Adj y x
  noLoop : ∀ x, ¬D.Adj x x
  paths : ∀ x y, ReflTransGen D.Adj x y
  noCycle : ∀ n, 3 ≤ n → ∀ f : ℕ → D.Face,
    (∀ i < n, D.Adj (f i) (f (i+1))) → f n = f 0 →
    ∃ j < n, ∃ k < n, j ≠ k ∧ f j = f k

theorem tree : D.IsTree := ⟨fun h => Or.symm h,D.loopless,D.connected,D.acyclic⟩

variable [Fintype B] [Fintype T]

theorem face_count : Fintype.card D.Face =
    2 * (1 + 2*q + Fintype.card B) + Fintype.card T +
      Fintype.card {t // D.split t = true} := by
  simp only [Face,Panel,Support,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_option,Fintype.card_fin]
  omega

def hingeEquiv : {p : D.Face × D.Face // D.Keeps p.1 p.2} ≃ {x : D.Face // x ≠ D.root} where
  toFun p := ⟨p.val.1,((D.keeps_iff _ _).mp p.property).1⟩
  invFun x := ⟨(x.val,D.parent x.val),D.outgoing x.property⟩
  left_inv p := Subtype.ext (Prod.ext rfl (D.parent_eq p.property))
  right_inv _ := rfl

theorem hinge_count :
    Fintype.card {p : D.Face × D.Face // D.Keeps p.1 p.2} + 1 = Fintype.card D.Face := by
  rw [Fintype.card_congr D.hingeEquiv,Fintype.card_subtype_compl]
  simp
  have := Fintype.card_pos_iff.mpr (show Nonempty D.Face from ⟨D.root⟩)
  omega

#print axioms tree
#print axioms backtrack
#print axioms hinge_count
end Layout
end
end FreeNet.Distributed.DividerTree
