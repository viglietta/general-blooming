import SolverShellShiftTags
import Margin

noncomputable section
namespace FreeNet.Distributed
open SaddleMount
open scoped Classical
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V]

abbrev last (E V : Type) [Fintype E] [Fintype V] := Fintype.card (E ⊕ V)
abbrev Index (E V : Type) [Fintype E] [Fintype V] := Fin (last E V + 1)
abbrev X (E V : Type) [Fintype E] [Fintype V] := E ⊕ Index E V × Bool
abbrev Y (E V : Type) [Fintype E] [Fintype V] := V ⊕ Index E V × Bool
abbrev Room (E V : Type) [Fintype E] [Fintype V] := State (X E V) (Y E V)

def index (p : E ⊕ V) : Index E V := (SerialTag.blockRank p).castSucc

theorem index_inj : Function.Injective (index (E:=E) (V:=V)) := by
  intro a b e
  apply SerialTag.blockRank_inj
  exact Fin.ext (congrArg (fun x : Index E V => x.val) e)

theorem index_lt (p : E ⊕ V) : (index p).val < last E V := (SerialTag.blockRank p).isLt

def wall : Bool → Band
  | false => top
  | true => bot

variable (G : Network E V) (j₀ : V) (key : E)

def rect : L (X E V) → R (Y E V) → Box
  | .x (.inl i), .b (.inl j) => ((G.gate j).band i).map (fun B => (bad (G.pos j i),B))
  | .x (.inl i), .g => if i = key then some (low,top) else none
  | .x (.inl i), .b (.inr (k,c)) =>
      if k = index (.inl i) then some (wall c,full) else none
  | .x (.inr (k,c)), .b (.inl j) =>
      if k = index (.inr j) then some (full,wall c) else none
  | .x (.inr (k,c)), .b (.inr (l,d)) =>
      if k = l then some (full,wall c)
      else if k.val = l.val+1 then some (wall d,full) else none
  | .x (.inr (k,_)), .p => if k.val = 0 then some (top,full) else none
  | .x (.inr (k,_)), .q => if k.val = 0 then some (bot,full) else none
  | .s, .b (.inl j) | .t, .b (.inl j) => if j = j₀ then some (bot,full) else none
  | .s, .g | .t, .g => some (top,full)
  | .s, .p | .s, .q => some (full,top)
  | .t, .p | .t, .q => some (full,bot)
  | .u, .g => some (full,bot)
  | .u, .p => some (top,full)
  | .u, .q => some (bot,full)
  | .v, .b (.inr (k,c)) | .w, .b (.inr (k,c)) =>
      if k.val = last E V then some (wall c,full) else none
  | _,_ => none

def misses (p : Room E V) :=
  ∀ l k, miss (rect G j₀ key l k) (readL p l) (readR p k)

def clear : Set (Room E V) := {p |
    ((∀ i, |p.1.1 i| ≤ 5) ∧ (∀ j, |p.1.2 j| ≤ 5) ∧ (∀ k, |p.2 k| ≤ 5)) ∧
    ∀ r, Near p r → misses G j₀ key r}

def start (a : E → Bool) : Room E V :=
  ((Sum.elim (enc a) (fun _ => 0),Sum.elim (G.selectors a) (fun _ => 0)),fun _ => 0)

def bits (p : Room E V) (i : E) := p.1.1 (.inl i)

theorem ordinary (p : Room E V) (j : V) (hs : (G.gate j).simple) :
    (∀ i, miss (rect G j₀ key (.x (.inl i)) (.b (.inl j))) (bits p i) (p.1.2 (.inl j))) ↔
    (|p.1.2 (.inl j)| ≤ 4 → (G.gate j).tests
      (fun i => |bits p i| ≤ 4 → 1 < G.score (bits p) j i) 0 (p.1.2 (.inl j))) :=
  G.ordinary j₀ ((bits p,fun j => p.1.2 (.inl j)),p.2) j hs

theorem safe_bits (hs : ∀ j, (G.gate j).simple) {p : Room E V}
    (h : misses G j₀ key p) (hc : ClosedBox p) (a : E → Bool) (ha : Completes (bits p) a) :
    G.legal a := by
  intro j
  have hg := (ordinary G j₀ key p j (hs j)).mp (fun i => h _ _) (hc.2.1 _)
  exact Gate.sound (Gate.mono hg (fun i hi => G.sign ha j i (hi (hc.1 _)))) le_rfl

#print axioms safe_bits
end FreeNet.Distributed
