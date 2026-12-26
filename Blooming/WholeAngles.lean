import FlatNecessary
import MountWhole

namespace FreeNet.Layout
noncomputable section
variable {E V : Type} (d : Layout E V) (G : Network E V) (j₀ : V)

def disjointPlates : Set (Angles E V) := {b | d.circle b ∧
    ∀ l k y z u w, (y,z) ∈ SaddleMount.plateL d G j₀ l →
      (u,w) ∈ SaddleMount.plateR d G j₀ k → d.rotL b l y z ≠ d.rotR b k u w}

theorem contains_cores : d.disjointPlates G j₀ ⊆ d.openCores G j₀ := by
  intro b hb
  refine ⟨hb.1, ?_⟩
  intro l k y z u w hl hk
  exact hb.2 l k y z u w
    (interior_subset (SaddleMount.inside_plateL _ _ _ _ hl))
    (interior_subset (SaddleMount.inside_plateR _ _ _ _ hk))

theorem clear_angle (hs : ∀ j, (G.gate j).simple) {a : State E V}
    (h : a ∈ G.clear j₀) : d.angles a ∈ d.disjointPlates G j₀ := by
  have ok := SaddleMount.plate_safe d G j₀ (SaddleMount.plate_strong d G j₀ hs h)
  refine ⟨fun i => Spin.valid_dial _ _ _, ?_⟩
  intro l k y z u w left right eq
  rw [d.placeL G j₀ a l k,d.placeR G j₀ a l k] at eq
  exact ok l k y z u w left right
    ((show Function.Injective SaddleMount.Vector.spatial by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h'
      simpa [SaddleMount.Vector.spatial] using h') eq)

theorem all_angles [Fintype E] [Fintype V] (hs : ∀ j, (G.gate j).simple)
    (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a)
    (S : Set (Angles E V)) (lo : d.disjointPlates G j₀ ⊆ S) (hi : S ⊆ d.openCores G j₀) :
    JoinedIn S (d.angles (G.start a)) (d.angles Network.released) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · exact fun h => (d.unrestricted_cores G j₀ hs hp ha).mp (h.mono hi)
  · intro run
    apply ((G.enough j₀ hp ha run).map d.angles_cont.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact lo (d.clear_angle G j₀ hs hz)

end
end FreeNet.Layout

namespace FreeNet
theorem opposite_plates {E V : Type} [Fintype E] [Fintype V] (G : Network E V)
    (j₀ : V) (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    {a : E → Bool} (ha : G.legal a) :
    let d := paper E V
    JoinedIn (d.disjointPlates G j₀) (d.angles (G.start a)) (d.angles Network.released) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) :=
  (paper E V).all_angles G j₀ hs hp ha _ (Set.Subset.refl _) ((paper E V).contains_cores G j₀)

#print axioms FreeNet.opposite_plates
end FreeNet
