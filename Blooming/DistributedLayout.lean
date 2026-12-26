import DistributedGrid

noncomputable section
namespace FreeNet.Distributed
open SaddleMount SaddlePolygon
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V]
  (G : Network E V) (j₀ : V) (key : E) (d : Layout (X E V) (Y E V))

theorem roofL (l : L (X E V)) {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ d.jmax + 1) :
    (x,d.r^6) ∈ coreL (grid G j₀ key d) l := by
  refine ⟨hx,hm,le_rfl,fun k => ?_⟩
  have D := (valid G j₀ key d).design l k
  have ht := support_low D D.h D.l D.j (J:=((grid G j₀ key d).face l k).B) (x:=x) (by rw [abs_of_nonneg hx]; exact hm.trans d.jm)
    (rect_bands G j₀ key l k).2.1
  exact ((support_iff D).mp ht).trans (half_le_self (pow_nonneg d.small.pos.le _))

theorem roofR (k : R (Y E V)) {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ d.imax + 1) :
    (x,-(d.r^6)) ∈ coreR (grid G j₀ key d) k := by
  refine ⟨hx,hm,le_rfl,fun l => ?_⟩
  let F := grid G j₀ key d
  let q := F.face l k
  have D : q.Design d.r := (valid G j₀ key d).design l k
  have ht := support_low D (h := -q.h) (by rw [abs_neg]; exact D.h) D.k D.i
    (x:=x) (by rw [abs_of_nonneg hx]; exact hm.trans d.im) (J:=q.A)
    (rect_bands G j₀ key l k).1.1
  have h := ((support_iff D).mp ht).trans (half_le_self (pow_nonneg d.small.pos.le _))
  change -(d.r^6) ≤ q.upper x
  unfold Pair.upper
  linarith only [h]

theorem seeds_subsetL (l : L (X E V)) :
    seedsL (grid G j₀ key d) l ⊆ coreL (grid G j₀ key d) l := by
  rintro _ ⟨b|⟨⟨k,test⟩,b⟩,rfl⟩
  · change ((if b then d.jmax + 1 else 0),d.r^6) ∈ _
    apply roofL <;> split <;> linarith [(d.cols .g).1,(d.cols .g).2]
  · have D := valid G j₀ key d
    have h := (rect_bands G j₀ key l k).2
    obtain ⟨a,z,t,u,v⟩ := (D.design l k).tipL_valid test (d.cols k).1 (d.cols k).2 h.1 h.2 b
    refine ⟨a,z,t,fun q => ?_⟩
    by_cases e : q = k
    · subst q; exact u
    · exact v _ (D.left l k q e)

theorem seeds_subsetR (k : R (Y E V)) :
    seedsR (grid G j₀ key d) k ⊆ coreR (grid G j₀ key d) k := by
  rintro _ ⟨b|⟨⟨l,test⟩,b⟩,rfl⟩
  · change ((if b then d.imax + 1 else 0),-(d.r^6)) ∈ _
    apply roofR <;> split <;> linarith [(d.rows .s).1,(d.rows .s).2]
  · have D := valid G j₀ key d
    have h := (rect_bands G j₀ key l k).1
    obtain ⟨a,z,t,u,v⟩ := (D.design l k).tipR_valid test (d.rows l).1 (d.rows l).2 h.1 h.2 b
    refine ⟨a,z,t,fun q => ?_⟩
    by_cases e : q = l
    · subst q; exact u
    · exact v _ (D.right l k q e)

#print axioms seeds_subsetL
#print axioms seeds_subsetR
end FreeNet.Distributed
