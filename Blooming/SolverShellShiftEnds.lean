import SolverShellShiftPicks
import DividerThin

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Schedule
open GuardSlots GuardPadding
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {E V : Type} [Fintype E] [Fintype V] [SerialTag E] [SerialTag V] {p q : ℕ}

abbrev LP (E : Type) (p : ℕ) := ((E ⊕ Fin p) × Bool) ⊕ Fin p
abbrev RP (V : Type) (q : ℕ) := ((V ⊕ Fin q) × Bool) ⊕ Fin q

def rowLabel : LP E p → L (X (E ⊕ Fin p) (V ⊕ Fin q))
  | .inl (i,c) => GuardSlots.stageL (some i,c)
  | .inr i => extraL p q i

def colLabel : RP V q → R (Y (E ⊕ Fin p) (V ⊕ Fin q))
  | .inl (j,d) => GuardSlots.stageR (some j,d)
  | .inr j => extraR p q j

theorem rows_inj : Function.Injective (rowLabel (E:=E) (V:=V) (p:=p) (q:=q)) := by
  rintro (⟨i,c⟩|i) (⟨j,d⟩|j) h
  · have e := GuardSlots.stageL_inj (show GuardSlots.stageL (V:=V ⊕ Fin q) (some i,c) =
        GuardSlots.stageL (some j,d) from h)
    simp at e
    rw [e.1,e.2]
  all_goals simp [rowLabel,extraL,GuardSlots.stageL] at h ⊢
  exact h

theorem cols_inj : Function.Injective (colLabel (E:=E) (V:=V) (p:=p) (q:=q)) := by
  rintro (⟨i,c⟩|i) (⟨j,d⟩|j) h
  · have e := GuardSlots.stageR_inj (show GuardSlots.stageR (E:=E ⊕ Fin p) (some i,c) =
        GuardSlots.stageR (some j,d) from h)
    simp at e
    rw [e.1,e.2]
  all_goals simp [colLabel,extraR,GuardSlots.stageR] at h ⊢
  exact h

variable (G : Network E V) (j₀ : V) (key : E)

theorem rows_cheap (u : LP E p) :
    left (net G p q) (.inl j₀) (.inl key) (rowLabel u) := by
  rcases u with ⟨i,c⟩|i
  · exact left_stage _ _ _ (some i,c)
  · exact extra_left G j₀ key p q i

theorem cols_cheap (v : RP V q) :
    right (net G p q) (.inl j₀) (.inl key) (colLabel v) := by
  rcases v with ⟨j,d⟩|j
  · exact right_stage _ _ _ (some j,d)
  · exact extra_right G j₀ key p q j

def Ordered (A B : Type) [Fintype A] [Fintype B] [SerialTag A] [SerialTag B] : Prop :=
  ∀ (a : A) (b : B), (index (Sum.inl (β:=B) a)).val <
    (index (Sum.inr (α:=A) b)).val

theorem vacant (order : Ordered (E ⊕ Fin p) (V ⊕ Fin q)) (u : LP E p) (v : RP V q) :
    rect (net G p q) (.inl j₀) (.inl key) (rowLabel u) (colLabel v) = none := by
  rcases u with ⟨i,c⟩|i <;> rcases v with ⟨j,d⟩|j
  · have h := order i j
    have a : index (Sum.inl (β:=V ⊕ Fin q) i) ≠ index (Sum.inr j) :=
      fun e => h.ne (congrArg Fin.val e)
    have b : (index (Sum.inl (β:=V ⊕ Fin q) i)).val ≠
        (index (Sum.inr (α:=E ⊕ Fin p) j)).val + 1 := by omega
    simp [rowLabel,colLabel,GuardSlots.stageL,GuardSlots.stageR,slot,rect,a,b]
  · simp [rowLabel,colLabel,GuardSlots.stageL,slot,extraR,rect,index_inj.eq_iff]
  · simp [rowLabel,colLabel,GuardSlots.stageR,slot,extraL,rect,index_inj.eq_iff]
  · simp [rowLabel,colLabel,extraL,extraR,rect,net,Gate.band]

#print axioms rows_inj
#print axioms vacant
end FreeNet.Distributed.Twelve.ShellScale.Schedule
