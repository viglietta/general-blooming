import SourceGadget

namespace FreeNet.Source
open SingleCut.Marked

variable {E J : Type}

abbrev Row (E : Type) := Tag → Lit E
abbrev Bits (E J : Type) := E ⊕ J × Port

def Consistent (r : Row E) : Prop := ∀ i j, (r i).1 = (r j).1 → (r i).2 = (r j).2
def accepts (r : Row E) (x : E → Bool) (i : Tag) : Prop :=
  Consistent r → x (r i).1 = (r i).2

def satisfies (F : J → Row E) (x : E → Bool) := ∀ j, ∃ i, x (F j i).1 = (F j i).2

theorem accepts_iff (r : Row E) (x : E → Bool) :
    (∃ i, accepts r x i) ↔ ∃ i, x (r i).1 = (r i).2 := by
  refine ⟨?_,fun ⟨i,e⟩ => ⟨i,fun _ => e⟩⟩
  rintro ⟨i,h⟩
  by_cases c : Consistent r
  · exact ⟨i,h c⟩
  unfold Consistent at c
  push Not at c
  obtain ⟨u,v,e,ne⟩ := c
  by_cases vv : x (r u).1 = (r u).2
  · exact ⟨u,vv⟩
  have eq (p q t : Bool) (np : p ≠ q) (nt : q ≠ t) : p = t := by
    cases p <;> cases q <;> cases t <;> simp_all
  exact ⟨v,by rw [← e]; exact eq _ _ _ vv ne⟩

theorem shared (F : J → Row E) {x y : E → Bool} (h : SingleCut.Flip (satisfies F) x y)
    (j : J) : ∃ i, accepts (F j) x i ∧ accepts (F j) y i := by
  obtain ⟨hx,hy,k,diff,eq⟩ := h
  obtain ⟨u,hu⟩ := hx j
  obtain ⟨v,hv⟩ := hy j
  by_cases a : (F j u).1 = k
  · by_cases b : (F j v).1 = k
    · exact ⟨u,fun _ => hu,by
        intro c
        have he := c u v (a.trans b.symm)
        rw [a] at hu ⊢
        rw [b] at hv
        exact hv.trans he.symm⟩
    exact ⟨v,fun _ => (eq _ b).trans hv,fun _ => hv⟩
  exact ⟨u,fun _ => hu,fun _ => (eq _ a).symm.trans hu⟩

inductive Test
  | fixed | outer | inner | banXZ | banWC
  | bindX | bindZ | bindWA | bindWB | bindC
  deriving DecidableEq, Fintype

def pin (j : J) (p : Port) : Bits E J := .inr (j,p)
def data (w : Bits E J → Bool) (i : E) := w (.inl i)
def block (w : Bits E J → Bool) (j : J) (p : Port) := w (pin j p)

noncomputable section
open Classical
def binding (j : J) (r : Row E) (p : Port) (i : Tag) : Gate (Bits E J) :=
  if Consistent r then .both (pin j p) (.inl (r i).1) (pin j .anchor) else .idle

def gateAt (j : J) (r : Row E) : Test → Gate (Bits E J)
  | .fixed => .unary (pin j .anchor)
  | .outer => .any (pin j .x) (pin j .u) (pin j .z)
  | .inner => .any (pin j .w) (pin j .u) (pin j .c)
  | .banXZ => .both (pin j .x) (pin j .z) (pin j .anchor)
  | .banWC => .both (pin j .w) (pin j .c) (pin j .anchor)
  | .bindX => binding j r .x .a
  | .bindZ => binding j r .z .b
  | .bindWA => binding j r .w .a
  | .bindWB => binding j r .w .b
  | .bindC => binding j r .c .c

def signAt (r : Row E) : Test → Bits E J → Bool
  | .fixed, _ => true
  | .outer, _ => true
  | .inner, .inr (_, .u) => false
  | .inner, _ => true
  | .bindX, .inl _ | .bindWA, .inl _ => (r .a).2
  | .bindZ, .inl _ | .bindWB, .inl _ => (r .b).2
  | .bindC, .inl _ => (r .c).2
  | _, .inr (_, .anchor) => true
  | _, _ => false

def machine (F : J → Row E) : Network (Bits E J) (J × Test) where
  gate z := gateAt z.1 (F z.1) z.2
  pos z := signAt (F z.1) z.2

variable (F : J → Row E)

theorem simple (z : J × Test) : ((machine F).gate z).simple := by
  rcases z with ⟨j,t⟩
  cases t <;> simp only [machine,gateAt,binding] <;> (try split) <;> simp [Gate.simple,pin]

private theorem all_tests {P : Test → Prop} :
    (∀ i, P i) ↔ P .fixed ∧ P .outer ∧ P .inner ∧ P .banXZ ∧ P .banWC ∧
      P .bindX ∧ P .bindZ ∧ P .bindWA ∧ P .bindWB ∧ P .bindC := by
  constructor
  · intro h
    exact ⟨h _,h _,h _,h _,h _,h _,h _,h _,h _,h _⟩
  · intro h i
    cases i <;> tauto

theorem legal (w : Bits E J → Bool) :
    (machine F).legal w ↔ ∀ j, Ok (accepts (F j) (data w)) (block w j) := by
  unfold Network.legal
  rw [Prod.forall]
  apply forall_congr'
  intro j
  rw [all_tests]
  by_cases h : Consistent (F j) <;>
    simp only [machine,gateAt,binding,h,ite_true,ite_false,Gate.holds,Network.inward,
      pin,signAt,Ok,block,data,accepts] <;> grind [cases Bool]

theorem protected_or : (machine F).protectedOR := by
  intro w hw z
  obtain ⟨j,t⟩ := z
  have h := (legal F w).mp hw j
  cases t <;> simp only [machine,gateAt,binding] <;> (try split) <;>
    simp only [Gate.protectedPair,Network.inward,signAt,pin] <;>
    first | exact h.2.2.1 | exact h.2.2.2.2.1

theorem project {w : Bits E J → Bool} (hw : (machine F).legal w) :
    satisfies F (data w) := fun j => (accepts_iff _ _).mp (sound ((legal F w).mp hw j))

end
end FreeNet.Source
