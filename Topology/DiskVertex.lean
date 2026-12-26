import DiskRay

noncomputable section
namespace SurfaceExact.Chart
open scoped Classical

variable {V E F X : Type} [TopologicalSpace X] {ends : E → Finset V}
  {sides : E → Finset F} {W : Set X} {a b : Flag ends sides}
  {u v : R3} {P : Finset E} {x : V}

private theorem radial_equal (c : Chart ends sides W) (P : Finset E) (hu : valid u)
    (hv : valid v) (e : c.point a u = c.point b v) : radial P a u = radial P b v := by
  obtain ⟨rfl,_,ee,_⟩ := (c.eq a b u v hu hv).mp e
  unfold radial
  rcases hu.2.1.eq_or_lt with h|h
  · have h' : max (2*u.2.2) (u.2.1 + u.2.2) = 2*(u.2.1+u.2.2) := by
      rw [max_eq_left (by linarith [hu.2.2.1] : u.2.1 + u.2.2 ≤ 2*u.2.2)]
      linarith
    rw [h']
    simp
  · rw [ee h]

private theorem ray_equal (c : Chart ends sides W) (hx : a.x = b.x)
    (hu : valid u) (hv : valid v) (e : c.point a u = c.point b v)
    {r : ℝ} (hr : 0 ≤ r) (hu' : valid (ray u r)) (hv' : valid (ray v r)) :
    c.point a (ray u r) = c.point b (ray v r) := by
  obtain ⟨rfl,_,hedge,hface⟩ := (c.eq a b u v hu hv).mp e
  apply (c.eq a b _ _ hu' hv').mpr
  refine ⟨rfl,fun _ => hx,fun h => hedge ?_,fun h => hface ?_⟩
  · exact pos_of_mul_pos_right h hr
  · exact pos_of_mul_pos_right h hr

private theorem ray_ker (c : Chart ends sides W) (hx : a.x = b.x)
    (hu : valid u) (hv : valid v) (ru : rimAt P ∅ a u) (rv : rimAt P ∅ b v)
    (i j : DiskI) :
    c.point a (ray u i.val) = c.point b (ray v j.val) ↔
      i = j ∧ (i = 0 ∨ c.point a u = c.point b v) := by
  constructor
  · intro e
    have eq := c.radial_equal P (ray_valid_le hu i) (ray_valid_le hv j) e
    rw [radial_scale _ _ _ i.property.1,radial_scale _ _ _ j.property.1,
      (radial_rim _ _ hu).mp ru,(radial_rim _ _ hv).mp rv,mul_one,mul_one] at eq
    have he : i = j := Subtype.ext eq
    subst j
    refine ⟨rfl,?_⟩
    rcases eq_or_ne i.val 0 with z|z
    · exact Or.inl (Subtype.ext z)
    have ux : ray (ray u i.val) i.val⁻¹ = u := by rw [ray_mul,inv_mul_cancel₀ z,ray_one hu]
    have vx : ray (ray v i.val) i.val⁻¹ = v := by rw [ray_mul,inv_mul_cancel₀ z,ray_one hv]
    have eq' := c.ray_equal hx (ray_valid_le hu i) (ray_valid_le hv i) e
      (inv_nonneg.mpr i.property.1) (by rwa [ux]) (by rwa [vx])
    rw [ux,vx] at eq'
    exact Or.inr eq'
  · rintro ⟨rfl,e⟩
    rcases e with rfl|e
    · apply (c.eq _ _ _ _ (ray_valid_le hu 0) (ray_valid_le hv 0)).mpr
      simpa [ray] using hx
    · exact c.ray_equal hx hu hv e i.property.1 (ray_valid_le hu i) (ray_valid_le hv i)

private abbrev Stalk (ends : E → Finset V) (sides : E → Finset F) (x : V) :=
  Σ _ : {a : Flag ends sides // a.x ∈ ({x} : Finset V)}, DiskI × DiskI

private def stalkRim (c : Chart ends sides W) (P : Finset E) (x : V) :
    Stalk ends sides x → c.rim P {x} ∅ × DiskI := fun q =>
  (⟨c.seg P ∅ q.1.val q.2.1,⟨q.1.val,q.1.property,_,(along_valid _ _ _ _).1,
    (along_valid _ _ _ _).2,rfl⟩⟩,q.2.2)

private def stalkZone (c : Chart ends sides W) (P : Finset E) (x : V) :
    Stalk ends sides x → X := fun q =>
  c.point q.1.val (ray (along P ∅ q.1.val q.2.1) q.2.2.val)

private theorem stalkRim_cont (c : Chart ends sides W) (P : Finset E) (x : V) :
    Continuous (c.stalkRim P x) := by
  apply continuous_sigma_iff.mpr
  intro p
  exact (((c.continuous p.val).comp ((along_cont P ∅ p.val).comp continuous_fst)).subtype_mk
    _).prodMk continuous_snd

private theorem stalkZone_cont (c : Chart ends sides W) (P : Finset E) (x : V) :
    Continuous (c.stalkZone P x) := by
  apply continuous_sigma_iff.mpr
  intro p
  let f := fun z : DiskI × DiskI => along P ∅ p.val z.1
  have cf : Continuous f := (along_cont _ _ _).comp continuous_fst
  suffices ch : Continuous (fun z : DiskI × DiskI => ray (f z) z.2.val) from
    (c.continuous p.val).comp ch
  unfold ray
  fun_prop

private theorem stalkRim_onto (c : Chart ends sides W) (P : Finset E) (x : V) :
    Function.Surjective (c.stalkRim P x) := by
  rintro ⟨⟨_,a,hx,u,hu,hr,rfl⟩,t⟩
  obtain ⟨s,rfl⟩ := along_onto a hu hr
  exact ⟨⟨⟨a,hx⟩,s,t⟩,rfl⟩

private theorem stalkZone_range (c : Chart ends sides W) (P : Finset E) (x : V) :
    Set.range (c.stalkZone P x) = c.zone P {x} := by
  ext y
  constructor
  · rintro ⟨⟨⟨a,hx⟩,s,t⟩,rfl⟩
    obtain ⟨hu,hr⟩ := along_valid P ∅ a s
    have hv := ray_valid_le hu t
    refine ⟨a,hx,_,hv,(radial_in P a hv).mpr ?_,rfl⟩
    rw [radial_scale _ _ _ t.property.1,(radial_rim P a hu).mp hr,mul_one]
    exact t.property.2
  · rintro ⟨a,hx,u,hu,hi,rfl⟩
    obtain ⟨s,t,rfl⟩ := ray_onto hu hi
    exact ⟨⟨⟨a,hx⟩,s,t⟩,rfl⟩

private theorem stalk_ker (c : Chart ends sides W) (P : Finset E) (x : V)
    (p q : Stalk ends sides x) :
    c.stalkZone P x p = c.stalkZone P x q ↔
      (c.stalkRim P x p).2 = (c.stalkRim P x q).2 ∧
      ((c.stalkRim P x p).2 = 0 ∨ (c.stalkRim P x p).1 = (c.stalkRim P x q).1) := by
  obtain ⟨⟨a,ha⟩,s,i⟩ := p
  obtain ⟨⟨b,hb⟩,t,j⟩ := q
  have hx := (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  obtain ⟨hu,ru⟩ := along_valid P ∅ a s
  obtain ⟨hv,rv⟩ := along_valid P ∅ b t
  refine (c.ray_ker hx hu hv ru rv i j).trans (and_congr_right' (or_congr_right' ?_))
  intro _
  constructor
  · intro eq
    apply Subtype.ext
    exact eq
  · intro eq
    exact congrArg (fun p : c.rim P {x} ∅ => p.val) eq

theorem vertexCone [T2Space X] [Fintype V] [Fintype E] [Fintype F]
    (c : Chart ends sides W) (P : Finset E) (x : V) (_H : Atlas ends sides) :
    IsCone (c.zone P {x}) (c.rim P {x} ∅) := by
  have ker := c.stalk_ker P x
  have onto := c.stalkRim_onto P x
  obtain ⟨h,ch,e⟩ := Disk.descend (c.stalkRim_cont P x) (c.stalkZone_cont P x) onto
    (fun p q eq => (ker p q).mpr (by rw [eq]; simp))
  refine ⟨h,ch,?_,?_,?_⟩
  · rw [← onto.range_comp h,show h ∘ c.stalkRim P x = c.stalkZone P x from funext e]
    exact c.stalkZone_range P x
  · rintro ⟨_,a,hx,u,hu,hr,rfl⟩
    obtain ⟨s,rfl⟩ := along_onto a hu hr
    exact (e ⟨⟨a,hx⟩,s,1⟩).trans (congrArg (c.point a) (ray_one hu))
  · intro p q
    obtain ⟨p,rfl⟩ := onto p
    obtain ⟨q,rfl⟩ := onto q
    rw [e,e]
    exact ker p q

end SurfaceExact.Chart
