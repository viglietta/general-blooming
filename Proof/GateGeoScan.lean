import GateGeoCost
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word}

abbrev Method (U : Type) := ∀ {Z : Type}, (Z → Word) → (Z → U) → Prop

variable {U V : Type} {H : Method U} {K : Method V} {A B : X → Set U}

structure Scan (H : Method U) (s : X → Word) (A : X → Set U) : Prop where
  finite : ∀ x, (A x).Finite
  scan : ∀ {Y : Type} {t : Y → Word} (f : Y → X), Computes t (fun y => s (f y)) →
    ∀ P : Y → U → Prop, (∀ {Z : Type} {r : Z → Word} (g : Z → Y),
      Computes r (fun z => t (g z)) → ∀ a : Z → U, H r a →
      (∀ z, a z ∈ A (f (g z))) → Can r (fun z => P (g z) (a z))) →
        Can t (fun y => ∀ a ∈ A (f y), P y a)

namespace Scan

theorem all (u : Scan H s A) (P : X → U → Prop)
    (h : ∀ {Y : Type} {t : Y → Word} (f : Y → X), Computes t (fun y => s (f y)) →
      ∀ a : Y → U, H t a → (∀ y, a y ∈ A (f y)) → Can t (fun y => P (f y) (a y))) :
    Can s (fun x => ∀ a ∈ A x, P x a) :=
  u.scan id (Computes.source _) P h

theorem some (u : Scan H s A) (P : X → U → Prop)
    (h : ∀ {Y : Type} {t : Y → Word} (f : Y → X), Computes t (fun y => s (f y)) →
      ∀ a : Y → U, H t a → (∀ y, a y ∈ A (f y)) → Can t (fun y => P (f y) (a y))) :
    Can s (fun x => ∃ a ∈ A x, P x a) :=
  (u.all (fun x a => ¬P x a) (fun f c a b d => (h f c a b d).no)).no.change (fun x => by simp)

theorem lift (u : Scan H s A) {f : Y → X} (v : Computes t (fun y => s (f y))) :
    Scan H t (fun y => A (f y)) where
  finite _ := u.finite _
  scan g a := u.scan (f ∘ g) (v.lift g a)

theorem change (u : Scan H s A) (g : ∀ x, A x = B x) : Scan H s B := (funext g) ▸ u

theorem singleton {a : X → U}
    (p : ∀ {Y : Type} {t : Y → Word} (f : Y → X), Computes t (fun y => s (f y)) →
      H t (fun y => a (f y))) : Scan H s (fun x => {a x}) where
  finite _ := Set.finite_singleton _
  scan f v P h := (h id (Computes.source _) _ (p f v) (fun _ => rfl)).change (fun y => by simp)

theorem union (u : Scan H s A) (v : Scan H s B) : Scan H s (fun x => A x ∪ B x) where
  finite x := (u.finite x).union (v.finite x)
  scan f a P h := by
    have l := u.scan f a P (fun g b w p q => h g b w p fun z => Or.inl (q z))
    have r := v.scan f a P (fun g b w p q => h g b w p fun z => Or.inr (q z))
    exact (l.both r).change fun _ => by simp [or_imp,forall_and]

theorem image (u : Scan H s A) (p : X → U → V)
    (h : ∀ {Y : Type} {t : Y → Word} (f : Y → X), Computes t (fun y => s (f y)) →
      ∀ a : Y → U, H t a → K t (fun y => p (f y) (a y))) :
    Scan K s (fun x => p x '' A x) where
  finite x := (u.finite x).image (p x)
  scan f a P m := by
    apply Can.change (u.scan f a (fun y b => P y (p (f y) b)) ?_) (fun _ => by simp)
    intro Z r g b w c d
    exact m g b _ (h (f ∘ g) (a.lift g b) w c) (fun z => ⟨_,d z,rfl⟩)

theorem restrict (u : Scan H s A) (p : X → U → Prop)
    (h : ∀ {Y : Type} {t : Y → Word} (f : Y → X), Computes t (fun y => s (f y)) →
      ∀ a : Y → U, H t a → Can t (fun y => p (f y) (a y)))
    (l : ∀ {Y Z : Type} {t : Y → Word} {r : Z → Word} {a : Y → U} (g : Z → Y),
      Computes r (fun z => t (g z)) → H t a → H r (fun z => a (g z))) :
    Scan H s (fun x => {v ∈ A x | p x v}) where
  finite x := (u.finite x).subset fun _ b => b.1
  scan f a P m := by
    apply Can.change (u.scan f a (fun y b => p (f y) b → P y b) ?_) (fun _ => by simp [and_imp])
    intro Z r g b w c d
    have k := h (f ∘ g) (a.lift g b) w c
    let R := {z : Z // p (f (g z)) (w z)}
    let j : R → Z := Subtype.val
    have q : Computes (r ∘ j) (fun z => r (j z)) := Computes.source _
    obtain ⟨v,vp,vh⟩ := m (g ∘ j) (b.lift j q) _ (l j q c) (fun z => ⟨d _,z.property⟩)
    apply Computes.change (Computes.choose k (Computes.map (Computes.source r) vp)
      (Computes.const _ [true]))
    intro z
    by_cases e : p (f (g z)) (w z)
    · have ez := vh (⟨z,e⟩ : R)
      change v (r z) = [decide (P (g z) (w z))] at ez
      simp [e,ez]
    simp [e]

theorem bind (u : Scan H s A) (p : X → U → Set V)
    (h : ∀ {Y : Type} {t : Y → Word} (f : Y → X), Computes t (fun y => s (f y)) →
      ∀ a : Y → U, H t a → Scan K t (fun y => p (f y) (a y)))
    (fin : ∀ x, ∀ a ∈ A x, (p x a).Finite) :
    Scan K s (fun x => ⋃ a ∈ A x, p x a) where
  finite x := (u.finite x).biUnion (fin x)
  scan f a P m := by
    apply Can.change (u.scan f a (fun y b => ∀ v ∈ p (f y) b, P y v) ?_) (fun _ => by simp; grind)
    intro Z r g b w c d
    apply (h (f ∘ g) (a.lift g b) w c).all (fun z v => P (g z) v)
    intro W t j l e k v
    exact m (g ∘ j) (b.lift j l) _ k (fun i => Set.mem_biUnion (d _) (v i))

end Scan

abbrev Rows {k : ℕ} (s : X → Word) (A : X → Set (Env k)) := Scan Row s A

#print axioms Scan.bind
#print axioms Scan.restrict
end ContinuousBlooming.Drawings.Integer.Gate
end
