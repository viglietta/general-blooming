import SurfaceArcs
import DiskGlue

noncomputable section
namespace SurfaceExact.Chart
open scoped Classical
set_option maxHeartbeats 700000

variable {V E F X : Type} [TopologicalSpace X]
  {ends : E → Finset V} {sides : E → Finset F} {W : Set X}
  {P I : Finset E} {S : Finset V} {x y : V} {e : E}

theorem zone_insert (c : Chart ends sides W) (P : Finset E) (S : Finset V) (y : V) :
    c.zone P (insert y S) = c.zone P S ∪ c.zone P {y} := by
  ext z
  constructor
  · rintro ⟨a, ha, r⟩
    rcases Finset.mem_insert.mp ha with ay | ax
    · exact .inr ⟨a, Finset.mem_singleton.mpr ay, r⟩
    · exact .inl ⟨a, ax, r⟩
  rintro (⟨a, ha, r⟩ | ⟨a, ha, r⟩)
  · exact ⟨a, Finset.mem_insert_of_mem ha, r⟩
  exact ⟨a, Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp ha)), r⟩

theorem rim_insert (c : Chart ends sides W) (P : Finset E) (e : E)
    (g : Grown ends S I) (out : y ∉ S) :
    c.rim P (insert y S) (insert e I) = c.rim P S (insert e I) ∪ c.rim P {y} {e} := by
  have same (a : Flag ends sides) (eq : a.x = y) (u : R3) :
      rimAt P (insert e I) a u ↔ rimAt P {e} a u := by
    have m : a.e ∉ I := fun mem => out (eq ▸ g.covered mem a.hx)
    simp only [rimAt, Finset.mem_insert, Finset.mem_singleton, m, or_false]
  ext z
  constructor
  · rintro ⟨a, ha, u, hu, r, h⟩
    rcases Finset.mem_insert.mp ha with ay | ax
    · exact .inr ⟨a, Finset.mem_singleton.mpr ay, u, hu, (same _ ay _).mp r, h⟩
    · exact .inl ⟨a, ax, u, hu, r, h⟩
  rintro (⟨a, ha, r⟩ | ⟨a, ha, u, hu, r, h⟩)
  · exact ⟨a, Finset.mem_insert_of_mem ha, r⟩
  have ay := Finset.mem_singleton.mp ha
  exact ⟨a, Finset.mem_insert.mpr (.inl ay), u, hu, (same _ ay _).mpr r, h⟩

theorem zone_includes (c : Chart ends sides W)
    (xe : x ∈ ends e) (hx : x ∈ S) (p : e ∈ P) : c.seam e ⊆ c.zone P S := by
  rintro z ⟨a, eq, u, hu, zero, low, rfl⟩
  let b : Flag ends sides := ⟨x,e,a.f,xe,eq ▸ a.hf⟩
  refine ⟨b, hx, u, hu, ?_, ?_⟩
  · rw [inside, ite_eq_left (show b.e ∈ P from p)]
    exact low
  rw [c.eq _ _ _ _ hu hu]
  exact ⟨rfl, fun k => False.elim (k.ne zero.symm), fun _ => eq.symm, fun _ => rfl⟩

theorem zone_meet (c : Chart ends sides W)
    (two : ∀ k, (ends k).card = 2)
    (g : Grown ends S I) (sat : Saturated ends P (insert y S) (insert e I))
    (out : y ∉ S) (hx : x ∈ S) (eq : ends e = {x,y}) :
    c.zone P S ∩ c.zone P {y} = c.seam e := by
  have p := sat.sub (Finset.mem_insert_self e I)
  apply Set.Subset.antisymm
  · rintro z ⟨⟨a, ha, u, hu, insideA, rfl⟩, b, hb, v, hv, _, chi⟩
    obtain ⟨rfl, xv, ee, _⟩ := (c.eq a b u v hu hv).mp chi.symm
    have by' := Finset.mem_singleton.mp hb
    have ne : a.x ≠ b.x := fun h => out ((h.trans by') ▸ ha)
    have zero : u.1 = 0 := le_antisymm (le_of_not_gt (fun pos => ne (xv pos))) hu.1
    have ep : a.e ∈ P := by
      by_contra miss
      rw [inside, ite_eq_right miss] at insideA
      linarith
    rw [inside, ite_eq_left ep] at insideA
    have high : 0 < u.2.1 := by linarith [hu.2.2.2]
    have edge := ee high
    have ymem : y ∈ ends a.e := by rw [edge, ← by']; exact b.hx
    have endpoints := pair_of_mem (two a.e) a.hx ymem (fun h => out (h ▸ ha))
    have inTree : a.e ∈ insert e I := by
      apply sat.full _ ep
      rw [endpoints]
      exact Finset.insert_subset (Finset.mem_insert_of_mem ha)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    have same : a.e = e := (Finset.mem_insert.mp inTree).resolve_right
      (fun mem => out (g.covered mem ymem))
    exact ⟨a, same, u, hu, zero, insideA, rfl⟩
  · exact fun _ m => ⟨c.zone_includes (x := x) (by rw [eq]; simp) hx p m,
      c.zone_includes (x := y) (by rw [eq]; simp) (Finset.mem_singleton_self _) p m⟩

variable [Fintype V] [Fintype E] [Fintype F] [T2Space X]

theorem Saturated.single (H : Atlas ends sides) (P : Finset E) (x : V) :
    Saturated ends P {x} ∅ := by
  refine ⟨Finset.empty_subset _, ?_⟩
  intro e _ sub
  have m := Finset.card_le_card sub
  rw [H.ends2, Finset.card_singleton] at m
  omega

omit [Fintype V] [Fintype E] in
theorem Saturated.prev (eq : ends e = {x,y}) (out : y ∉ S)
    (sat : Saturated ends P (insert y S) (insert e I)) :
    Saturated ends P S I := by
  refine ⟨fun _ m => sat.sub (Finset.mem_insert_of_mem m), ?_⟩
  intro k kp ks
  have ka := sat.full _ kp (ks.trans (Finset.subset_insert _ _))
  rcases Finset.mem_insert.mp ka with same | mem
  · subst k
    exact False.elim (out (ks (by rw [eq]; simp)))
  exact mem

theorem grown_cone (c : Chart ends sides W) (H : Atlas ends sides)
    (one : ∀ v : V, IsCone (c.zone P {v}) (c.rim P {v} ∅))
    (g : Grown ends S I) (sat : Saturated ends P S I) :
    IsCone (c.zone P S) (c.rim P S I) := by
  induction g with
  | start x => exact one x
  | @attach S I x y e g xS yS out eq ih =>
    have old := sat.prev eq yS
    obtain ⟨f, k, diff, pair⟩ := Finset.card_eq_two.mp (H.sides2 e)
    have ff : f ∈ sides e := by rw [pair]; simp
    have kk : k ∈ sides e := by rw [pair]; simp
    have xe : x ∈ ends e := by rw [eq]; simp
    have ye : y ∈ ends e := by rw [eq]; simp
    let a : Flag ends sides := ⟨x,e,f,xe,ff⟩
    let b : Flag ends sides := ⟨x,e,k,xe,kk⟩
    let u : Flag ends sides := ⟨y,e,f,ye,ff⟩
    let v : Flag ends sides := ⟨y,e,k,ye,kk⟩
    have p := sat.sub (Finset.mem_insert_self e I)
    obtain ⟨J, cj, ij, j0, j1, im⟩ := c.seam_arc (a := a) (b := b) rfl diff (H.sides2 e)
    obtain ⟨K, left, kset⟩ := c.cut_rim H g old (a := a) (b := b) xS rfl rfl
      diff p out cj ij j0 j1 im
    have j0' : J 0 = c.top u := j0.trans (c.top_eq rfl rfl)
    have j1' : J 1 = c.top v := j1.trans (c.top_eq rfl rfl)
    obtain ⟨L, right, lset⟩ := c.cut_rim H (.start y) (Saturated.single H P y)
      (a := u) (b := v) (Finset.mem_singleton_self _) rfl rfl diff p (Finset.notMem_empty _)
      cj ij j0' j1' im
    have msg := (c.zone_meet H.ends2 g sat yS xS eq).trans im.symm
    have glue := (ih old).glue (one y) left right msg
    rw [kset, lset] at glue
    rw [c.zone_insert, c.rim_insert P e g yS]
    exact glue

end SurfaceExact.Chart
end
