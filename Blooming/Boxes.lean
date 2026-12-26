import Release
import Mount

namespace FreeNet
noncomputable section
open SaddleMount
variable {E V : Type}

inductive L (E : Type)
  | x (i : E) | s | t | u | v | w
  deriving Fintype
inductive R (V : Type)
  | b (j : V) | g | p | q
  deriving Fintype

def readL (r : State E V) : L E → ℝ
  | .x i => r.1.1 i
  | .s => r.2 .s
  | .t => r.2 .t
  | .u => r.2 .u
  | .v => r.2 .v
  | .w => r.2 .w
def readR (r : State E V) : R V → ℝ
  | .b j => r.1.2 j
  | .g => r.2 .g
  | .p => r.2 .p
  | .q => r.2 .q

abbrev Box := Option (Band × Band)
def full : Band := ⟨-4,4,by norm_num⟩
def top : Band := ⟨4,4,le_rfl⟩
def bot : Band := ⟨-4,-4,le_rfl⟩
def low : Band := ⟨-4,1,by norm_num⟩
def bad : Bool → Band
  | true => low
  | false => ⟨-1,4,by norm_num⟩

def miss (b : Box) (x y : ℝ) : Prop :=
  ∀ A B, b = some (A,B) → A.Contains x → B.Contains y → False

def Gate.simple : Gate E → Prop
  | .both a b c | .any a b c => a ≠ b ∧ a ≠ c ∧ b ≠ c
  | _ => True

open Classical in
def Gate.band (g : Gate E) (i : E) : Option Band :=
  match g with
  | .both a b c =>
    if i = a then some ⟨-4,0,by norm_num⟩ else
    if i = b ∨ i = c then some ⟨0,4,by norm_num⟩ else none
  | .any a b c =>
    if i = a then some ⟨-4,-1,by norm_num⟩ else
    if i = b then some ⟨-1,1,by norm_num⟩ else
    if i = c then some ⟨1,4,by norm_num⟩ else none
  | .unary a => if i = a then some full else none
  | .idle => none

theorem Gate.lookup {g : Gate E} (hs : g.simple) (f : E → Prop) (y : ℝ) :
    (∀ i B, g.band i = some B → B.Contains y → f i) ↔ (|y| ≤ 4 → g.tests f 0 y) := by
  classical
  cases g with
  | idle => simp [band, tests]
  | unary a =>
    simp [band, tests, full, Band.Contains, abs_le]
  | both a b c =>
    obtain ⟨ab,ac,bc⟩ := hs
    constructor
    · intro h
      have ha := h a
      have hb := h b
      have hc := h c
      simp [band,tests, Band.Contains, abs_le, ab.symm, ac.symm] at ha hb hc ⊢
      grind
    · intro h i B e l
      simp only [tests,abs_le] at h
      simp only [band] at e
      split_ifs at e <;> simp_all only [Option.some.injEq]
      all_goals subst B; simp only [Band.Contains] at l; grind
  | any a b c =>
    obtain ⟨ab,ac,bc⟩ := hs
    constructor
    · intro h
      have ha := h a
      have hb := h b
      have hc := h c
      simp [band, tests, Band.Contains, abs_le, ab.symm, ac.symm, bc.symm] at ha hb hc ⊢
      grind
    · intro h i B e l
      simp only [tests,abs_le] at h
      simp only [band] at e
      split_ifs at e <;> simp_all only [Option.some.injEq]
      all_goals subst B; simp only [Band.Contains] at l; grind

namespace Network
variable (G : Network E V)

open Classical in
def rect (j₀ : V) : L E → R V → Box
  | .x i, .b j => ((G.gate j).band i).map (fun B => (bad (G.pos j i), B))
  | .x _, .g => some (low, top)
  | .s, .b j | .t, .b j => if j = j₀ then some (bot, full) else none
  | .s, .g | .t, .g => some (top, full)
  | .s, .p | .s, .q => some (full, top)
  | .t, .p | .t, .q => some (full, bot)
  | .v, .b _ => some (full, top)
  | .w, .b _ => some (full, bot)
  | .u, .g => some (full, bot)
  | _, .p => some (top, full)
  | _, .q => some (bot, full)
  | _, _ => none

theorem ordinary (j₀ : V) (r : State E V) (j : V) (hs : (G.gate j).simple) :
    (∀ i, miss (G.rect j₀ (.x i) (.b j)) (r.1.1 i) (r.1.2 j)) ↔
    (|r.1.2 j| ≤ 4 → (G.gate j).tests
      (fun i => |r.1.1 i| ≤ 4 → 1 < G.score r.1.1 j i) 0 (r.1.2 j)) := by
  rw [← Gate.lookup hs]
  apply forall_congr'
  intro i
  cases e : (G.gate j).band i <;> cases w : G.pos j i <;>
    simp [miss, rect, e, w, bad, low, Band.Contains, score, abs_le] <;> grind

end Network
end
end FreeNet
