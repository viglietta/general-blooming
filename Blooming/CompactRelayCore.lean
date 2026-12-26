import Boxes
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

noncomputable section
namespace FreeNet.CompactRelay
open scoped Classical
variable {E V : Type} [Fintype V]

variable (G : Network E V)

abbrev Uses (i : E) := {j // ((G.gate j).band i).isSome}
abbrev Slot (i : E) := Fin (2 * Fintype.card (Uses G i) + 1)
abbrev Link := Σ i, Fin (2 * Fintype.card (Uses G i))
abbrev Edge := (Σ i, Slot G i) ⊕ Link G
abbrev Row := V ⊕ (Link G × Bool)

def middle (i : E) : Slot G i := ⟨Fintype.card (Uses G i), by omega⟩

def prev (l : Link G) : Edge G := .inl ⟨l.1,l.2.castSucc⟩
def next (l : Link G) : Edge G := .inl ⟨l.1,l.2.succ⟩

theorem diff (l : Link G) : prev G l ≠ next G l := by
  simp [prev,next,Fin.ext_iff]

def copy (a : E → Bool) : Edge G → Bool
  | .inl p => a p.1
  | .inr _ => true

def project (x : Edge G → Bool) (i : E) := x (.inl ⟨i,middle G i⟩)

@[simp] theorem project_copy (a : E → Bool) : project G (copy G a) = a := rfl

theorem finish : copy G (fun _ : E => true) = fun _ => true := by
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

def slot (j : V) (i : E) : Slot G i :=
  if h : ((G.gate j).band i).isSome then
    let n := Fintype.card (Uses G i)
    let k := Fintype.equivFin (Uses G i) ⟨j,h⟩
    if G.pos j i then ⟨k.val, by omega⟩ else ⟨n+1+k.val, by dsimp [n]; omega⟩
  else middle G i

def read (j : V) (i : E) : Edge G := .inl ⟨i,slot G j i⟩

theorem read_inj (j : V) : Function.Injective (read G j) := by
  intro i k eq
  exact congrArg Sigma.fst (Sum.inl.inj eq)

theorem row_inj (i : E) {j k : V} (hj : ((G.gate j).band i).isSome)
    (hk : ((G.gate k).band i).isSome) (eq : slot G j i = slot G k i) : j = k := by
  have e : (⟨j,hj⟩ : Uses G i) = ⟨k,hk⟩ := by
    apply (Fintype.equivFin (Uses G i)).injective
    apply Fin.ext
    simp only [slot, hj, hk, dite_true, Fin.ext_iff] at eq
    split_ifs at eq <;> simp only at eq <;> omega
  exact congrArg Subtype.val e

def net : Network (Edge G) (Row G) where
  gate
    | .inl j => rename (read G j) (G.gate j)
    | .inr (l,false) => .both (prev G l) (next G l) (.inr l)
    | .inr (l,true) => .unary (.inr l)
  pos
    | .inl j,.inl ⟨i,_⟩ => G.pos j i
    | .inr (l,false),q => if q = prev G l then false else true
    | _,_ => true

theorem simple (hs : ∀ j, (G.gate j).simple) (j : Row G) : ((net G).gate j).simple := by
  rcases j with j|⟨l,b⟩
  · have h := hs j
    change (rename (read G j) (G.gate j)).simple
    cases e : G.gate j <;> rw [e] at h <;>
      simp only [rename,Gate.simple,ne_eq,(read_inj G j).eq_iff] <;> exact h
  · cases b
    · exact ⟨diff G l,by simp [prev],by simp [next]⟩
    · trivial

def Chain (x : Edge G → Bool) : Prop := ∀ l : Link G, x (prev G l) = true → x (next G l) = true

theorem legal_iff (x : Edge G → Bool) : (net G).legal x ↔
    (∀ j, (G.gate j).holds (fun i => x (read G j i) = G.pos j i)) ∧
    Chain G x ∧ (∀ l, x (.inr l) = true) := by
  have orig (j : V) : ((net G).gate (.inl j)).holds ((net G).inward x (.inl j)) ↔
      (G.gate j).holds (fun i => x (read G j i) = G.pos j i) :=
    holds (read G j) (G.gate j) ((net G).inward x (.inl j))
  have step (l : Link G) :
      ((net G).gate (.inr (l,false))).holds ((net G).inward x (.inr (l,false))) ↔
      (x (prev G l) = false ∨ x (next G l) = true ∧ x (.inr l) = true) := by
    simp [net,Network.inward,Gate.holds,(diff G l).symm,show Sum.inr l ≠ prev G l by simp [prev]]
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
      cases he : x (prev G l)
      · exact .inl rfl
      · exact .inr ⟨hc l he,hp l⟩
    · exact hp l

theorem legal {a : E → Bool} (ha : G.legal a) : (net G).legal (copy G a) :=
  (legal_iff G _).mpr ⟨ha, fun _ h => h, fun _ => rfl⟩

theorem Chain.mono {x : Edge G → Bool} (h : Chain G x) (i : E) {k m : Slot G i}
    (hle : k.val ≤ m.val) (hk : x (.inl ⟨i,k⟩) = true) : x (.inl ⟨i,m⟩) = true := by
  obtain ⟨v,hv⟩ := m
  change k.val ≤ v at hle
  induction v, hle using Nat.le_induction with
  | base => exact hk
  | succ v _ ih =>
    exact h ⟨i,⟨v,by omega⟩⟩ (ih (by omega))

theorem project_inward {x : Edge G → Bool} (h : Chain G x) (j : V) (i : E)
    (hi : x (read G j i) = G.pos j i) : G.inward (project G x) j i := by
  unfold Network.inward project
  unfold read at hi
  cases hs : G.pos j i
  · rw [hs] at hi
    by_contra hn
    have eq := h.mono G i (k:=middle G i) (m:=slot G j i)
      (by unfold slot; split <;> simp [middle,hs] <;> omega) (by simpa using hn)
    simp [hi] at eq
  · rw [hs] at hi
    exact h.mono G i (by unfold slot; split <;> simp [middle,hs]) hi

theorem project_legal {x : Edge G → Bool} (h : (net G).legal x) : G.legal (project G x) := by
  obtain ⟨ho,hc,_⟩ := (legal_iff G x).mp h
  exact fun j => holds_mono _ (ho j) (project_inward G hc j)

theorem protectedOR (hp : G.protectedOR) : (net G).protectedOR := by
  rintro x hx (j|⟨l,b⟩)
  · exact protected_mono (read G j) (G.gate j) (p:=(net G).inward x (.inl j))
      (hp _ (project_legal G hx) j) (project_inward G ((legal_iff G x).mp hx).2.1 j)
  · cases b <;> trivial

#print axioms protectedOR
end FreeNet.CompactRelay
