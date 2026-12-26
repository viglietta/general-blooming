import DiskBase

noncomputable section
namespace SurfaceExact

structure BitCover (X ι : Type) [TopologicalSpace X] where
  U : ι → Set X
  bits : ι → ι → Bool
  op : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  triple : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → (bits i j ^^ bits j k) = bits i k

namespace BitCover

variable {X ι Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (C : BitCover X ι)

def Solves (f : Y → X) (b : ι → Y → Bool) : Prop :=
  (∀ i z, IsOpen {y | f y ∈ C.U i ∧ b i y = z}) ∧
    ∀ i j y, f y ∈ C.U i → f y ∈ C.U j → (b i y ^^ b j y) = C.bits i j

def HasBits (f : Y → X) : Prop := ∃ b, C.Solves f b

theorem xor_cancel (x y : Bool) : (x ^^ (x ^^ y)) = y := by
  cases x <;> cases y <;> rfl

theorem xor_pair (x y z : Bool) : ((x ^^ y) ^^ (x ^^ z)) = (y ^^ z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem xor_flip (x y z : Bool) (h : (x ^^ y) = z) : (x ^^ z) = y := by
  rw [← h,xor_cancel]

theorem has_const (p : X) : C.HasBits (fun _ : Y => p) := by
  obtain ⟨k,hk⟩ := C.cover p
  refine ⟨fun i _ => C.bits k i,?_,?_⟩
  · intro i z
    apply isOpen_iff_forall_mem_open.mpr
    exact fun x hx => ⟨Set.univ,fun _ _ => hx,isOpen_univ,Set.mem_univ x⟩
  · intro i j y hi hj
    exact xor_flip _ _ _ (C.triple k i j p hk hi hj)

theorem has_comp {f : Y → X} (h : C.HasBits f) {g : Z → Y} (cg : Continuous g) :
    C.HasBits (f ∘ g) := by
  obtain ⟨b,op,pair⟩ := h
  exact ⟨fun i => b i ∘ g,fun i z => (op i z).preimage cg,fun i j z => pair i j (g z)⟩

theorem transport {f g : Y → X} (cg : Continuous g)
    (near : ∀ y, ∃ i, f y ∈ C.U i ∧ g y ∈ C.U i) (h : C.HasBits f) :
    C.HasBits g := by
  obtain ⟨b,op,pair⟩ := h
  choose k fk gk using near
  let b' := fun i y => b (k y) y ^^ C.bits (k y) i
  have val (i j : ι) (y : Y) (fj : f y ∈ C.U j) (gj : g y ∈ C.U j) (gi : g y ∈ C.U i) :
      b' i y = (b j y ^^ C.bits j i) := by
    unfold b'
    rw [← C.triple (k y) j i (g y) (gk y) gj gi,← pair _ _ y (fk y) fj,
      ← Bool.xor_assoc,xor_cancel]
  refine ⟨b',?_,?_⟩
  · intro i z
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨hi,hz⟩
    refine ⟨_ ,?_,((op (k y) (b (k y) y)).inter ((C.op (k y)).preimage cg)).inter
      ((C.op i).preimage cg),⟨⟨⟨fk y,rfl⟩,gk y⟩,hi⟩⟩
    rintro w ⟨⟨⟨a,e⟩,b₁⟩,c⟩
    refine ⟨c,?_⟩
    rw [val i (k y) w a b₁ c,e]
    exact hz
  · intro i j y hi hj
    unfold b'
    rw [xor_pair]
    exact xor_flip _ _ _ (C.triple _ _ _ _ (gk y) hi hj)

theorem near [CompactSpace Y] (H : Y × Z → X) (h : Continuous H) (t : Z) :
    ∃ V : Set Z, IsOpen V ∧ t ∈ V ∧ ∀ s ∈ V, ∀ y, ∃ i, H (y,t) ∈ C.U i ∧ H (y,s) ∈ C.U i := by
  let W := ⋃ i, {p : Y × Z | H (p.1,t) ∈ C.U i ∧ H p ∈ C.U i}
  have op : IsOpen W := isOpen_iUnion fun i =>
    ((C.op i).preimage (h.comp (continuous_fst.prodMk continuous_const))).inter
      ((C.op i).preimage h)
  have sub : Set.univ ×ˢ ({t} : Set Z) ⊆ W := by
    rintro ⟨y,z⟩ ⟨_,hz⟩
    obtain rfl : z = t := hz
    obtain ⟨i,hi⟩ := C.cover (H (y,z))
    exact Set.mem_iUnion.mpr ⟨i,hi,hi⟩
  obtain ⟨A,V,_,ov,ha,hv,s⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton op sub
  exact ⟨V,ov,hv rfl,fun z hz y => Set.mem_iUnion.mp (s
    (show (y,z) ∈ A ×ˢ V from ⟨ha (Set.mem_univ y),hz⟩))⟩

theorem homotopy [CompactSpace Y] [PreconnectedSpace Z] (H : Y × Z → X)
    (h : Continuous H) {t : Z} (start : C.HasBits (fun y => H (y,t))) (s : Z) :
    C.HasBits (fun y => H (y,s)) := by
  let A := {z | C.HasBits (fun y => H (y,z))}
  have ct (z : Z) : Continuous (fun y => H (y,z)) := h.comp (continuous_id.prodMk continuous_const)
  have oc : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro u hu
      obtain ⟨V,op,mem,ok⟩ := C.near H h u
      refine ⟨V,?_,op,mem⟩
      intro v hv hv'
      apply hu
      apply C.transport (f := fun y => H (y,v)) (ct u) _ hv'
      intro y
      obtain ⟨i,hi,hj⟩ := ok v hv y
      exact ⟨i,hj,hi⟩
    · apply isOpen_iff_forall_mem_open.mpr
      intro u hu
      obtain ⟨V,op,mem,ok⟩ := C.near H h u
      exact ⟨V,fun v hv => C.transport (ct v) (ok v hv) hu,op,mem⟩
  change s ∈ A
  rw [oc.eq_univ ⟨t,start⟩]
  exact Set.mem_univ _

end BitCover
end SurfaceExact
