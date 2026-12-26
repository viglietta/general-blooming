import IncidenceCheck
import IncidenceTransfer

noncomputable section
namespace SmallLock
open ContinuousBlooming.Drawings.Integer
open SaddleShell
open scoped Classical

theorem incidence13 {D : FiniteDrawing.Data (Fin 13)}
    (P : Fin 10 → Point) (Q : Fin 18 → Point)
    (hp : Function.Injective P) (hq : Function.Injective Q)
    (hd : ∀ i, D i = ((rows13 i).map (fun a => (P a.1, Q a.2))).toFinset) :
    Gate.Sphere D ∧ Gate.Links D ∧ Gate.Net D ∧ (Gate.nodes D).card = 10 ∧
    (∀ i, (Gate.corners D i).card = (rows13 i).length ∧
      (Gate.targets D i).card = (rows13 i).length) ∧
    (Finset.univ.filter (fun i => (Gate.corners D i).card = 3)).card = 10 ∧
    (Finset.univ.filter (fun i => (Gate.corners D i).card = 4)).card = 3 :=
  Incidence.checked13.realize P Q hp hq hd

theorem incidence16 {D : FiniteDrawing.Data (Fin 16)}
    (P : Fin 10 → Point) (Q : Fin 18 → Point)
    (hp : Function.Injective P) (hq : Function.Injective Q)
    (hd : ∀ i, D i = ((rows16 i).map (fun a => (P a.1, Q a.2))).toFinset) :
    Gate.Sphere D ∧ Gate.Links D ∧ Gate.Net D ∧ (Gate.nodes D).card = 10 ∧
    (∀ i, (Gate.corners D i).card = (rows16 i).length ∧
      (Gate.targets D i).card = (rows16 i).length) ∧
    (Finset.univ.filter (fun i => (Gate.corners D i).card = 3)).card = 16 ∧
    (Finset.univ.filter (fun i => (Gate.corners D i).card = 4)).card = 0 ∧
    (∀ i, (Gate.corners D i).card = 3) := by
  obtain ⟨s, l, e, v, k, t, q⟩ := Incidence.checked16.realize P Q hp hq hd
  have lengths : ∀ i, (rows16 i).length = 3 := by decide +kernel
  exact ⟨s, l, e, v, k, t, q, fun i => (k i).1.trans (lengths i)⟩

end SmallLock
end
