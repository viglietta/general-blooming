import Boxes
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

noncomputable section
namespace FreeNet.Relay
open scoped Classical
variable {E V : Type} [Fintype V]

abbrev Slot (V : Type) [Fintype V] := Fin (2 * Fintype.card V + 1)
abbrev Link (E V : Type) [Fintype V] := E × Fin (2 * Fintype.card V)
abbrev Edge (E V : Type) [Fintype V] := (E × Slot V) ⊕ Link E V
abbrev Row (E V : Type) [Fintype V] := V ⊕ (Link E V × Bool)

def middle (V : Type) [Fintype V] : Slot V := ⟨Fintype.card V, by omega⟩

def prev (l : Link E V) : Edge E V := .inl (l.1,l.2.castSucc)
def next (l : Link E V) : Edge E V := .inl (l.1,l.2.succ)

theorem diff (l : Link E V) : prev l ≠ next l := by
  simp [prev,next,Fin.ext_iff]

def copy (V : Type) [Fintype V] (a : E → Bool) : Edge E V → Bool
  | .inl p => a p.1
  | .inr _ => true

def project (x : Edge E V → Bool) (i : E) := x (.inl (i,middle V))

@[simp] theorem project_copy (a : E → Bool) : project (copy V a) = a := rfl

theorem finish (V : Type) [Fintype V] : copy V (fun _ : E => true) = fun _ => true := by
  funext i; cases i <;> rfl

def rename {X : Type} (f : E → X) : Gate E → Gate X
  | .both i j k => .both (f i) (f j) (f k)
  | .any i j k => .any (f i) (f j) (f k)
  | .unary i => .unary (f i)
  | .idle => .idle

theorem holds {X : Type} (f : E → X) (g : Gate E) (p : X → Prop) :
    (rename f g).holds p ↔ g.holds (fun i => p (f i)) := by cases g <;> rfl

theorem holds_mono (g : Gate E) {p q : E → Prop} (h : g.holds p) (imp : ∀ i, p i → q i) :
    g.holds q := by cases g <;> simp only [Gate.holds] at * <;> grind

theorem protected_mono {X : Type} (f : E → X) (g : Gate E) {p : X → Prop} {q : E → Prop}
    (h : g.protectedPair q) (imp : ∀ i, p (f i) → q i) : (rename f g).protectedPair p := by
  cases g <;> simp only [Gate.protectedPair,rename] at *; grind

variable (G : Network E V)

def slot (j : V) (i : E) : Slot V :=
  let n := Fintype.card V
  let k := Fintype.equivFin V j
  if G.pos j i then ⟨k.val, by omega⟩ else ⟨n+1+k.val, by dsimp [n]; omega⟩

def read (j : V) (i : E) : Edge E V := .inl (i,slot G j i)

theorem read_inj (j : V) : Function.Injective (read G j) := by
  intro i k eq
  exact congrArg Prod.fst (Sum.inl.inj eq)

theorem row_inj (i : E) : Function.Injective (fun j => slot G j i) := by
  intro j k eq
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  simp only [slot, Fin.ext_iff] at eq
  split_ifs at eq <;> simp only at eq <;> omega

def net : Network (Edge E V) (Row E V) where
  gate
    | .inl j => rename (read G j) (G.gate j)
    | .inr (l,false) => .both (prev l) (next l) (.inr l)
    | .inr (l,true) => .unary (.inr l)
  pos
    | .inl j,.inl (i,_) => G.pos j i
    | .inr (l,false),q => if q = prev l then false else true
    | _,_ => true

theorem simple (hs : ∀ j, (G.gate j).simple) (j : Row E V) : ((net G).gate j).simple := by
  rcases j with j|⟨l,b⟩
  · have h := hs j
    change (rename (read G j) (G.gate j)).simple
    cases e : G.gate j <;> rw [e] at h <;>
      simp only [rename,Gate.simple,ne_eq,(read_inj G j).eq_iff] <;> exact h
  · cases b
    · exact ⟨diff l,by simp [prev],by simp [next]⟩
    · trivial

def Chain (x : Edge E V → Bool) : Prop := ∀ l : Link E V, x (prev l) = true → x (next l) = true

theorem legal_iff (x : Edge E V → Bool) : (net G).legal x ↔
    (∀ j, (G.gate j).holds (fun i => x (read G j i) = G.pos j i)) ∧
    Chain x ∧ (∀ l, x (.inr l) = true) := by
  have orig (j : V) : ((net G).gate (.inl j)).holds ((net G).inward x (.inl j)) ↔
      (G.gate j).holds (fun i => x (read G j i) = G.pos j i) :=
    holds (read G j) (G.gate j) ((net G).inward x (.inl j))
  have step (l : Link E V) :
      ((net G).gate (.inr (l,false))).holds ((net G).inward x (.inr (l,false))) ↔
      (x (prev l) = false ∨ x (next l) = true ∧ x (.inr l) = true) := by
    simp [net,Network.inward,Gate.holds,(diff l).symm,show Sum.inr l ≠ prev l by simp [prev]]
  constructor
  · intro h
    refine ⟨fun j => (orig j).mp (h _),?_,fun l => h (.inr (l,true))⟩
    intro l hl
    rcases (step l).mp (h _) with hn|hp
    · simp [hl] at hn
    · exact hp.1
  · rintro ⟨ho,hc,hp⟩ (j|⟨l,b⟩)
    · exact (orig j).mpr (ho j)
    cases b
    · apply (step l).mpr
      cases he : x (prev l)
      · exact .inl rfl
      · exact .inr ⟨hc l he,hp l⟩
    · exact hp l

theorem legal {a : E → Bool} (ha : G.legal a) : (net G).legal (copy V a) :=
  (legal_iff G _).mpr ⟨ha, fun _ h => h, fun _ => rfl⟩

theorem Chain.mono {x : Edge E V → Bool} (h : Chain x) (i : E) {k m : Slot V}
    (hle : k.val ≤ m.val) (hk : x (.inl (i,k)) = true) : x (.inl (i,m)) = true := by
  obtain ⟨v,hv⟩ := m
  change k.val ≤ v at hle
  induction v, hle using Nat.le_induction with
  | base => exact hk
  | succ v _ ih =>
    exact h (i,⟨v,by omega⟩) (ih (by omega))

theorem project_inward {x : Edge E V → Bool} (h : Chain x) (j : V) (i : E)
    (hi : x (read G j i) = G.pos j i) : G.inward (project x) j i := by
  unfold Network.inward project
  unfold read at hi
  cases hs : G.pos j i
  · rw [hs] at hi
    by_contra hn
    have eq := h.mono i (k:=middle V) (m:=slot G j i)
      (by simp [slot,middle,hs]; omega) (by simpa using hn)
    simp [hi] at eq
  · rw [hs] at hi
    exact h.mono i (by simp [slot,middle,hs]) hi

theorem project_legal {x : Edge E V → Bool} (h : (net G).legal x) : G.legal (project x) := by
  obtain ⟨ho,hc,_⟩ := (legal_iff G x).mp h
  exact fun j => holds_mono _ (ho j) (project_inward G hc j)

theorem protectedOR (hp : G.protectedOR) : (net G).protectedOR := by
  rintro x hx (j|⟨l,b⟩)
  · exact protected_mono (read G j) (G.gate j) (p:=(net G).inward x (.inl j))
      (hp _ (project_legal G hx) j) (project_inward G ((legal_iff G x).mp hx).2.1 j)
  · cases b <;> trivial

#print axioms protectedOR
end FreeNet.Relay
