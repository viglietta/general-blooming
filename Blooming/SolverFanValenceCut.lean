import SolverTreeNet
import SolverTreeEdges

noncomputable section
namespace TriangleTree.Growth.Valence
open Set
open scoped Classical
set_option maxHeartbeats 325000
set_option maxRecDepth 4096
variable {α β κ ι : Type}

def Two (P : ι → Prop) : Prop :=
  ∀ i j k, P i → P j → P k → i = j ∨ k = i ∨ k = j

def hits (s : ι → Set α) (x y : α) (i : ι) := x ∈ s i ∧ y ∈ s i

def Clean (s : ι → Set α) := ∀ x y, x ≠ y → Two (hits s x y)

theorem Two.transfer {P : ι → Prop} {Q : κ → Prop} (h : Two P) (f : ι → κ)
    (e : ∀ k, Q k → ∃ i, P i ∧ f i = k) : Two Q := by
  intro x y z p q r
  obtain ⟨i,a,rfl⟩ := e _ p
  obtain ⟨j,b,rfl⟩ := e _ q
  obtain ⟨k,c,rfl⟩ := e _ r
  exact (h i j k a b c).imp (congrArg f) (Or.imp (congrArg f) (congrArg f))

theorem Two.swap {s : ι → Set α} {x y : α} (p : Two (hits s y x)) : Two (hits s x y) :=
  fun i j k h l m => p i j k h.symm l.symm m.symm

theorem two_fin {P : ι → Prop} (f : Fin 2 → ι) (h : ∀ i, P i → ∃ b, f b = i) : Two P := by
  have d : Two (fun _ : Fin 2 => True) := by intro i j k _ _ _; omega
  apply d.transfer f
  intro i p
  obtain ⟨b,rfl⟩ := h _ p
  exact ⟨b,trivial,rfl⟩

variable {a : κ → Bool × ι} {s : ι → Set α} {u : κ → Bool → α} {v : Bool → α}

def boundary (s : ι → Set α) (u : κ → Bool → α) (v : Bool → α) :
    ι ⊕ Option κ → Set α
  | .inl i => s i
  | .inr none => range v
  | .inr (some p) => range (u p)

def actual (κ : Type) {ι : Type} (b : Bool) : ι ⊕ Option κ → Rim.Panel ι κ
  | .inl i => if b then Rim.bottom i else Rim.top i
  | .inr none => Rim.link (if b then 1 else 0)
  | .inr (some p) => Rim.strip p 0

theorem loose (k : κ) (b : Bool) (y : Rim.Label α κ) :
    Two (hits (Rim.mesh a s u v) (Rim.extra k b) y) := by
  apply two_fin (Rim.strip k)
  rintro (((i|j)|i)|⟨p,j⟩) ⟨h,_⟩
  · obtain ⟨_,_,c⟩ := h
    cases c
  · fin_cases j <;> simp [Rim.mesh,Rim.extra,Rim.pair,Rim.name] at h
  · obtain ⟨_,_,c⟩ := h
    cases c
  have e : p = k := by
    fin_cases j <;> simp [Rim.mesh,Rim.extra,Rim.pair,Rim.mount,Rim.name] at h <;> grind
  subst p
  exact ⟨j,rfl⟩

theorem level {b c : Bool} {x y : α} (e : b ≠ c) :
    Two (hits (Rim.mesh a s u v) (Rim.name b x) (Rim.name c y)) := by
  apply two_fin Rim.link
  rintro (((i|j)|i)|⟨p,j⟩) ⟨l,r⟩
  · simp [Rim.mesh,Rim.name] at l r
    grind
  · exact ⟨j,rfl⟩
  · simp [Rim.mesh,Rim.name] at l r
    grind
  fin_cases j <;> simp [Rim.mesh,Rim.name,Rim.pair,Rim.mount,Rim.extra] at l r <;> grind

theorem cover {x y : α} (b : Bool) (e : x ≠ y) (q : Two (hits (boundary s u v) x y)) :
    Two (hits (Rim.mesh a s u v) (Rim.name b x) (Rim.name b y)) := by
  apply q.transfer (actual κ b)
  rintro (((i|j)|i)|⟨p,j⟩) ⟨l,r⟩
  · cases b <;> simp [Rim.mesh,Rim.name] at l r
    exact ⟨.inl i,⟨l,r⟩,rfl⟩
  · refine ⟨.inr none,?_⟩
    change (x ∈ range v ∧ y ∈ range v) ∧ _
    cases b <;> fin_cases j <;> simp [Rim.mesh,Rim.name,Rim.pair] at l r
    · exact ⟨⟨by cases l with | inl h => exact ⟨false,h.symm⟩ | inr h => exact ⟨true,h.symm⟩,
          by cases r with | inl h => exact ⟨false,h.symm⟩ | inr h => exact ⟨true,h.symm⟩⟩,rfl⟩
    · grind
    · grind
    exact ⟨⟨by cases l with | inl h => exact ⟨true,h.symm⟩ | inr h => exact ⟨false,h.symm⟩,
        by cases r with | inl h => exact ⟨true,h.symm⟩ | inr h => exact ⟨false,h.symm⟩⟩,rfl⟩
  · cases b <;> simp [Rim.mesh,Rim.name] at l r
    exact ⟨.inl i,⟨l,r⟩,rfl⟩
  refine ⟨.inr (some p),?_⟩
  change (x ∈ range (u p) ∧ y ∈ range (u p)) ∧ _
  fin_cases j <;> simp [Rim.mesh,Rim.name,Rim.pair,Rim.mount,Rim.extra] at l r
  · refine ⟨⟨?_,?_⟩,rfl⟩
    · cases l
      · exact ⟨false,by grind⟩
      exact ⟨true,by grind⟩
    cases r
    · exact ⟨false,by grind⟩
    exact ⟨true,by grind⟩
  grind

theorem clean (d : Clean (boundary s u v)) (a : κ → Bool × ι) :
    Clean (Rim.mesh a s u v) := by
  rintro (⟨b,x⟩|⟨p,c⟩) (⟨d',y⟩|⟨q,g⟩) h
  · by_cases e : b = d'
    · subst d'
      have t : x ≠ y := by rintro rfl; contradiction
      exact cover b t (d _ _ t)
    exact level e
  · exact Two.swap (loose _ _ _)
  · exact loose _ _ _
  exact loose _ _ _

#print axioms clean
end TriangleTree.Growth.Valence
