import SurfaceSegmentLaw
import DiskArc

noncomputable section
namespace SurfaceExact.Chart
open scoped Classical
set_option maxHeartbeats 650000

variable {V E F X : Type} [TopologicalSpace X]
  {ends : E → Finset V} {sides : E → Finset F} {W : Set X}
  {P I J : Finset E} {S : Finset V} {e : E}

def seam (c : Chart ends sides W) (e : E) : Set X :=
  {z | ∃ a : Flag ends sides, a.e = e ∧ ∃ u, valid u ∧ u.1 = 0 ∧ u.2.2 ≤ 1/2 ∧ c.point a u = z}

def top (c : Chart ends sides W) (a : Flag ends sides) := c.point a (0,1/2,1/2)

def arm (c : Chart ends sides W) (a : Flag ends sides) (t : DiskI) :=
  c.point a (0,1-t.val/2,t.val/2)

theorem arm_valid (t : DiskI) : valid (0,1-t.val/2,t.val/2) :=
  ⟨le_rfl, by linarith [t.property.2], by linarith [t.property.1], by ring⟩

theorem top_valid : valid (0,1/2,1/2) := by norm_num [valid]
theorem center_valid : valid (0,1,0) := by norm_num [valid]

theorem seg_end (c : Chart ends sides W) (sub : I ⊆ P) (a : Flag ends sides)
    (m : a.e ∈ I) : c.seg P I a 1 = c.top a := by
  rw [seg, along_one sub, ite_eq_left m]
  rfl

theorem arm_range (c : Chart ends sides W) (a : Flag ends sides) :
    DiskArc (Set.range (c.arm a)) (c.point a (0,1,0)) (c.top a) := by
  refine ⟨c.arm a, ?_, ?_, ?_, ?_, rfl⟩
  · exact (c.continuous a).comp
      (show Continuous (fun t : DiskI => ((0,1-t.val/2,t.val/2) : R3)) by fun_prop)
  · intro s t eq
    rw [arm, arm, c.eq _ _ _ _ (arm_valid s) (arm_valid t)] at eq
    exact Subtype.ext (by linarith [(Prod.mk.inj (Prod.mk.inj eq.1).2).2])
  · norm_num [arm]
  · norm_num [arm, top]

theorem arm_mem (c : Chart ends sides W) (a : Flag ends sides) (t : DiskI) :
    c.arm a t ∈ c.seam a.e :=
  ⟨a, rfl, _, arm_valid t, rfl, by dsimp; linarith [t.property.2], rfl⟩

theorem arm_hit (c : Chart ends sides W) {a b : Flag ends sides}
    {u : R3} (hu : valid u) (hz : u.1 = 0) (hl : u.2.2 ≤ 1/2)
    (edge : a.e = b.e) (side : a.f = b.f) :
    c.point a u ∈ Set.range (c.arm b) := by
  let t : DiskI := ⟨2*u.2.2, by constructor <;> linarith [hu.2.2.1]⟩
  have eq : (0,1-t.val/2,t.val/2) = u := by
    apply Prod.ext hz.symm
    apply Prod.ext
    · dsimp [t]
      linarith [hu.2.2.2]
    · dsimp [t]
      ring
  refine ⟨t, ?_⟩
  rw [arm, eq, c.eq _ _ _ _ hu hu]
  exact ⟨rfl, fun h => False.elim (h.ne hz.symm), fun _ => edge.symm, fun _ => side.symm⟩

theorem top_eq (c : Chart ends sides W) {a b : Flag ends sides} (edge : a.e = b.e)
    (side : a.f = b.f) : c.top a = c.top b := by
  rw [top, top, c.eq _ _ _ _ top_valid top_valid]
  exact ⟨rfl, fun h => False.elim (lt_irrefl _ h), fun _ => edge, fun _ => side⟩

theorem seam_arc (c : Chart ends sides W) {a b : Flag ends sides}
    (edge : a.e = b.e) (diff : a.f ≠ b.f) (two : (sides a.e).card = 2) :
    DiskArc (c.seam a.e) (c.top a) (c.top b) := by
  have pair := pair_of_mem two a.hf (show b.f ∈ sides a.e by rw [edge]; exact b.hf) diff
  have eq : c.seam a.e = Set.range (c.arm a) ∪ Set.range (c.arm b) := by
    ext z
    constructor
    · rintro ⟨d, de, u, hu, hz, hl, rfl⟩
      have m : d.f ∈ ({a.f,b.f} : Finset F) := by rw [← pair, ← de]; exact d.hf
      rcases Finset.mem_insert.mp m with m | m
      · exact .inl (c.arm_hit hu hz hl de m)
      exact .inr (c.arm_hit hu hz hl (de.trans edge) (Finset.mem_singleton.mp m))
    · rintro (⟨t, rfl⟩ | ⟨t,rfl⟩)
      · exact c.arm_mem a t
      rw [edge]
      exact c.arm_mem b t
  rw [eq]
  have middle : c.point b (0,1,0) = c.point a (0,1,0) := by
    rw [c.eq _ _ _ _ center_valid center_valid]
    exact ⟨rfl, fun h => False.elim (lt_irrefl _ h), fun _ => edge.symm, fun h => False.elim (lt_irrefl _ h)⟩
  have right := c.arm_range b
  rw [middle] at right
  apply (c.arm_range a).reverse.join right
  rintro z ⟨s,rfl⟩ ⟨t,h⟩
  rw [arm, arm, c.eq _ _ _ _ (arm_valid t) (arm_valid s)] at h
  have nt : ¬ 0 < t.val/2 := fun ht => diff (h.2.2.2 ht).symm
  have lt : s.val/2 = t.val/2 := (Prod.mk.inj (Prod.mk.inj h.1).2).2.symm
  have zz : s = 0 := Subtype.ext (by change s.val = 0; linarith [s.property.1])
  rw [zz]
  norm_num [arm]

theorem seam_cover (c : Chart ends sides W) (p : e ∈ P) (miss : e ∉ I)
    {x : V} (hx : x ∈ S) (xe : x ∈ ends e) :
    c.rim P S I = c.seam e ∪ c.rim P S (insert e I) := by
  ext z
  constructor
  · rintro ⟨a, ha, u, hu, r, rfl⟩
    by_cases eq : a.e = e
    · rw [rimAt, eq, ite_eq_left p] at r
      rcases r with h | ⟨_, hz, hl⟩
      · exact .inr ⟨a, ha, u, hu, by rw [rimAt, eq, ite_eq_left p]; exact .inl h, rfl⟩
      exact .inl ⟨a,eq,u,hu,hz,hl,rfl⟩
    exact .inr ⟨a, ha, u, hu, by simpa only [rimAt, Finset.mem_insert, eq, false_or] using r, rfl⟩
  rintro (⟨a, eq, u, hu, hz, hl, rfl⟩ | ⟨a, ha, u, hu, r, rfl⟩)
  · let b : Flag ends sides := ⟨x,e,a.f,xe,eq ▸ a.hf⟩
    refine ⟨b,hx,u,hu,?_,?_⟩
    · rw [rimAt, ite_eq_left (show b.e ∈ P from p)]
      exact .inr ⟨miss, hz, hl⟩
    rw [c.eq _ _ _ _ hu hu]
    exact ⟨rfl, fun h => False.elim (h.ne hz.symm), fun _ => eq.symm, fun _ => rfl⟩
  refine ⟨a, ha, u, hu, ?_, rfl⟩
  by_cases ep : a.e ∈ P
  · rw [rimAt, ite_eq_left ep] at r ⊢
    exact r.imp_right fun m => ⟨fun t => m.1 (Finset.mem_insert_of_mem t), m.2⟩
  · rw [rimAt, ite_eq_right ep] at r ⊢
    exact r

theorem seam_meet (c : Chart ends sides W) (S : Finset V) (I : Finset E)
    {a b : Flag ends sides} (edge : a.e = b.e) (p : a.e ∈ P)
    (diff : a.f ≠ b.f) (two : (sides a.e).card = 2) (z : X)
    (u : z ∈ c.seam a.e) (v : z ∈ c.rim P S (insert a.e I)) :
    z = c.top a ∨ z = c.top b := by
  obtain ⟨r, er, w, hw, hz, hl, rfl⟩ := u
  obtain ⟨d, _, k, hk, rd, eq⟩ := v
  have raw := (c.eq r d w k hw hk).mp eq.symm
  obtain rfl := raw.1
  have ed : d.e = a.e :=
    (raw.2.2.1 (by linarith [hw.2.2.2])).symm.trans er
  rw [rimAt, ed, ite_eq_left p] at rd
  have level := rd.resolve_right (fun h => h.1 (Finset.mem_insert_self _ _))
  have ww : w = (0,1/2,1/2) := Prod.ext hz (Prod.ext (by dsimp; linarith [hw.2.2.2]) level)
  rw [ww]
  have pair := pair_of_mem two a.hf (show b.f ∈ sides a.e by rw [edge]; exact b.hf) diff
  have m : r.f ∈ ({a.f,b.f} : Finset F) := by rw [← pair, ← er]; exact r.hf
  rcases Finset.mem_insert.mp m with m | m
  · exact .inl (c.top_eq er m)
  · exact .inr (c.top_eq (er.trans edge) (Finset.mem_singleton.mp m))

end SurfaceExact.Chart
end
