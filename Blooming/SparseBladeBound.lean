import SparseBladeHull
import SparseIncidence

noncomputable section
namespace SaddleMount
open FreeNet SaddlePolygon
variable {E V : Type} (d : Layout E V) (G : Network E V) (j₀ : V)

private theorem roof_in {I : Type} {f : I → Line} {s M H : ℝ} (v : Valid s M H f)
    (b : Bool) : ((if b then M else 0), s*H) ∈ clipped s M H f := by
  let x := if b then M else 0
  have h : 0 ≤ x ∧ x ≤ M := by cases b <;> simp [x,v.wide.le]
  refine ⟨h.1,h.2,?_,fun i => ?_⟩
  · change s*(s*H) ≤ H
    rw [← mul_assoc,v.sign,one_mul]
  · change (f i).atX x ≤ s*(s*H)
    rw [← mul_assoc,v.sign,one_mul]
    exact (v.slack i x h.1 h.2).trans (half_le_self v.tall.le)

theorem seeds_subsetL (l : L E) :
    seedsL (d.build G j₀) l ⊆ coreL (d.build G j₀) l := by
  rintro _ ⟨b|⟨⟨k,test⟩,b⟩,rfl⟩
  · rw [coreL_eq]
    simpa only [sparseEnds,Layout.build,one_mul,neg_one_mul] using roof_in (row_valid d G j₀ l) b
  · have D := d.valid G j₀
    have h := (rect_bands G j₀ l k).2
    obtain ⟨a,z,t,u,v⟩ := (D.design l k).tipL_valid test (d.cols k).1 (d.cols k).2 h.1 h.2 b
    refine ⟨a,z,t,fun q => ?_⟩
    by_cases e : q = k
    · subst q; exact u
    · exact v _ (D.left l k q e)

theorem seeds_subsetR (k : R V) :
    seedsR (d.build G j₀) k ⊆ coreR (d.build G j₀) k := by
  rintro _ ⟨b|⟨⟨l,test⟩,b⟩,rfl⟩
  · rw [coreR_eq]
    simpa only [sparseEnds,Layout.build,one_mul,neg_one_mul] using roof_in (col_valid d G j₀ k) b
  · have D := d.valid G j₀
    have h := (rect_bands G j₀ l k).1
    obtain ⟨a,z,t,u,v⟩ := (D.design l k).tipR_valid test (d.rows l).1 (d.rows l).2 h.1 h.2 b
    refine ⟨a,z,t,fun q => ?_⟩
    by_cases e : q = l
    · subst q; exact u
    · exact v _ (D.right l k q e)

theorem thickL (l : L E) :
    (interior (convexHull ℝ (seedsL (d.build G j₀) l))).Nonempty := by
  let F := d.build G j₀
  obtain ⟨k,test⟩ : ∃ k, (F.face l k).tested = true := by
    cases l <;> exact ⟨.p,rfl⟩
  let p := F.face l k
  have D : p.Design F.r := (d.valid G j₀).design l k
  have v := (rect_bands G j₀ l k).2
  obtain ⟨x,a,b⟩ := exists_between D.loL_lt
  obtain ⟨h1,h2,h3,_⟩ := D.chordL test (d.cols k).1 (d.cols k).2 v.1 v.2 a.le b.le
  obtain ⟨y,h4,h5⟩ := exists_between h3
  exact ⟨(x,y),stripL F l k test h1 h2 ⟨a,b,h4,h5⟩⟩

theorem thickR (k : R V) :
    (interior (convexHull ℝ (seedsR (d.build G j₀) k))).Nonempty := by
  let F := d.build G j₀
  obtain ⟨l,test⟩ : ∃ l, (F.face l k).tested = true := by
    cases k <;> first | exact ⟨.v,rfl⟩ | exact ⟨.s,rfl⟩
  let p := F.face l k
  have D : p.Design F.r := (d.valid G j₀).design l k
  have v := (rect_bands G j₀ l k).1
  obtain ⟨x,a,b⟩ := exists_between D.loR_lt
  obtain ⟨h1,h2,h3,_⟩ := D.chordR test (d.rows l).1 (d.rows l).2 v.1 v.2 a.le b.le
  obtain ⟨y,h4,h5⟩ := exists_between h3
  exact ⟨(x,y),stripR F k l test h1 h2 ⟨a,b,h4,h5⟩⟩

end SaddleMount
