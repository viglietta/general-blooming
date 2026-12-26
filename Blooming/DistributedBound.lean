import DistributedPlates
import ForkTransfer

noncomputable section
namespace FreeNet.Distributed
open SaddleMount SaddlePolygon Complexity Bridge
open ForkTransfer (G E V j₀ a)
variable {n : ℕ} (I : SingleCut.Instance n)

abbrev layout := paper (X (E I) (V I)) (Y (E I) (V I))

def allowed (strict : Bool) :=
  if strict then plateFree (G I) (j₀ I) (key I) (layout I)
  else interiorFree (G I) (j₀ I) (key I) (layout I)

theorem motion (strict : Bool) :
    JoinedIn (allowed I strict) (start (G I) (a I)) Network.released ↔ I.canReverse := by
  apply table_iff I
  · apply (plate_strong _ _ _ (layout I)).trans
    apply (plate_safe _ _ _ (layout I)).trans
    cases strict
    · exact strict_loose _ _ _ _
    · exact Set.Subset.refl _
  · intro r h hb
    apply force _ _ _ (valid _ _ _ (layout I)) r _ hb
    apply loose_free _ _ _ (layout I)
    cases strict
    · exact h
    · exact strict_loose _ _ _ _ h

theorem small :
    (∀ l, ∃ P : Boundary.Outline (plateL (G I) (j₀ I) (key I) (layout I) l), P.verts.card ≤ 14) ∧
    (∀ k, ∃ P : Boundary.Outline (plateR (G I) (j₀ I) (key I) (layout I) k), P.verts.card ≤ 14) :=
  ⟨outlineL _ _ _ _ (ForkTransfer.occurrence I),outlineR _ _ _ _ (ForkTransfer.unary I)⟩

def interpreted (strict : Bool) : Language :=
  Source.Wire.recorded (fun i => JoinedIn (allowed i.2 strict)
    (start (G i.2) (a i.2)) Network.released)

theorem complete (strict : Bool) :
    TapeSpace.InPSPACE (interpreted strict) ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A (interpreted strict) :=
  Source.Table.complete _ (fun i => motion i.2 strict)

#print axioms motion
#print axioms small
#print axioms complete
end FreeNet.Distributed
