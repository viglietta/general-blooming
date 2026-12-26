import SolverTriangularSerialPolicy

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open ForkRelay
variable {A B : Type} [Fintype B] (G : Network A B)

theorem renamed {D : Type} {F : A → D} (inj : Function.Injective F)
    (g : Gate A) (i : A) : (CompactRelay.rename F g).band (F i) = g.band i := by
  cases g <;> simp [CompactRelay.rename,Gate.band,inj.eq_iff]

theorem fromGate [SerialTag B] (q : Edge G) (j : B) :
    contact (net G) q (.inl j) =
      if q = read G j (owner G q) then contact G (owner G q) j else none := by
  by_cases h : q = read G j (owner G q)
  · rw [ite_eq_left h]
    generalize t : owner G q = i at h ⊢
    rw [h]
    change ((CompactRelay.rename (read G j) (G.gate j)).band (read G j i)).map
      (fun b => (G.pos j (owner G (read G j i)),b)) = _
    rw [renamed (read_inj G j),owner_read]
    rfl
  · rw [ite_eq_right h]
    have e : (CompactRelay.rename (read G j) (G.gate j)).band q = none := by
      by_contra b
      have z : ((CompactRelay.rename (read G j) (G.gate j)).band q).isSome := by
        cases t : (CompactRelay.rename (read G j) (G.gate j)).band q with
        | none => exact (b t).elim
        | some _ => rfl
      obtain ⟨i,rfl,_⟩ := CompactRelay.exists_read (read G j) (G.gate j) q z
      exact h (by rw [owner_read])
    change ((CompactRelay.rename (read G j) (G.gate j)).band q).map
      (fun b => (G.pos j (owner G q),b)) = none
    rw [e]
    rfl

theorem fromLink [SerialTag B] (q : Edge G) (l : Link G) :
    contact (net G) q (.inr l) =
      if early G l then
        if q = next G l then some (true,bothLo)
        else if q = prev G l then some (false,bothHi)
        else if q = .inr l then some (false,bothHi) else none
      else
        if q = prev G l then some (false,bothLo)
        else if q = next G l then some (true,bothHi)
        else if q = .inr l then some (true,bothHi) else none := by
  by_cases e : early G l <;> simp only [contact,net,e,ite_true,ite_false,Gate.band]
  all_goals
    split_ifs <;> first | rfl | simp_all [bothLo,bothHi]

omit [Fintype B] in
theorem fromPad (m n : ℕ) (q : A ⊕ Fin m) (l : B ⊕ Fin n) :
    contact (GuardPadding.net G m n) q l =
      Sum.elim (fun i => Sum.elim (fun j => contact G i j) (fun _ => none) l)
        (fun _ => none) q := by
  rcases q with i|i <;> rcases l with j|j
  · change ((CompactRelay.rename (Sum.inl (β:=Fin m)) (G.gate j)).band (.inl i)).map
      (fun b => (G.pos j i,b)) = contact G i j
    rw [renamed Sum.inl_injective]
    rfl
  · rfl
  · change ((CompactRelay.rename (Sum.inl (β:=Fin m)) (G.gate j)).band (.inr i)).map
      (fun b => (true,b)) = none
    cases G.gate j <;> simp [CompactRelay.rename,Gate.band]
  · rfl

#print axioms fromGate
#print axioms fromLink
#print axioms fromPad
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
