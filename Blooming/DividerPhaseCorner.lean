import DividerPhaseCornerLabels
import ShellCreaseFit

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion Set
open scoped Classical

variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T) (G : T.Physical)
  (h0 : T.Safe 0) (h1 : T.Safe 1)
  {d e : X.layout.Face} {P Q : Point} {w : ℝ × ℝ}

include G h0 in
theorem linked_corner (ne : d ≠ e) (na : ¬ X.layout.Adj d e)
    (hp : P ∈ X.polygon d) (a : X.labels.linked P d e) :
    P ∈ vertices (X.polygon d) := by
  refine ⟨hp,?_⟩
  intro x hx y hy u hu eq
  by_contra n
  let i := (X.unpack d).1
  have v {p} (h : p ∈ X.polygon d) : p ∈ (T.plate i).volume :=
    Plate.Face.volume (a := (X.unpack d).2) h
  have s : (T.plate i).splitAt P := ⟨x,v hx,y,v hy,u,hu,eq,n⟩
  obtain ⟨b,c,f⟩ := G.two_labels h0 X.labels s (v hp)
  exact na ((X.labels.few f ((X.contains P d).mp hp) a).resolve_left ne)

def patch (d : X.layout.Face) := X.draw d '' X.polygon d

include h1 in
theorem planar_injective (hp : P ∈ X.polygon d) (hq : Q ∈ X.polygon d)
    (he : X.draw d P = X.draw d Q) : P = Q := by
  apply Placement.dist_zero
  rw [← X.planar_rigid h1 hp hq,he]
  simp [dist2]

include h1 in
theorem extreme_draw (h : P ∈ vertices (X.polygon d)) :
    Convex ℝ (X.patch d \ {X.draw d P}) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(X.planar_convex h1 d) hx.1 hy.1 ha hb hab,?_⟩
  intro eq
  change a • x + b • y = X.draw d P at eq
  rcases ha.eq_or_lt with ha|ha
  · exact hy.2 (show y = X.draw d P by simpa [← ha,show b = 1 by linarith] using eq)
  rcases hb.eq_or_lt with hb|hb
  · exact hx.2 (show x = X.draw d P by simpa [← hb,show a = 1 by linarith] using eq)
  obtain ⟨u,hu,rfl⟩ := hx.1
  obtain ⟨v,hv,rfl⟩ := hy.1
  have ht : b ∈ UnitRange := ⟨hb.le,by linarith⟩
  have f : mix3 u v b = P := by
    apply X.planar_injective h1 (mix_in (X.unpack d).2.convex hu hv ht) h.1
    rw [X.planar_segment h1 hu hv ht,show 1-b = a by linarith,eq]
  have e := (h.2 u hu v hv b ⟨hb,by linarith⟩ f).1
  exact hx.2 (congrArg (X.draw d) e)

include G h0 h1 in
theorem corner_contact (ne : d ≠ e) (na : ¬ X.layout.Adj d e)
    (hit : w ∈ X.patch d ∩ X.patch e) :
    Convex ℝ (X.patch d \ {w}) ∧ Convex ℝ (X.patch e \ {w}) ∧
    ∃ P ∈ vertices (X.polygon d) ∩ vertices (X.polygon e),
      X.draw d P = w ∧ X.draw e P = w ∧ X.labels.linked P d e := by
  obtain ⟨⟨P,hp,rfl⟩,⟨Q,hq,he⟩⟩ := hit
  obtain ⟨eql,link⟩ := (X.planar_exact h0 h1 hp hq).mp he.symm
  subst Q
  have a := X.linked_corner G h0 ne na hp link
  have b := X.linked_corner G h0 ne.symm (fun e => na (Or.symm e)) hq (X.labels.sym link)
  exact ⟨X.extreme_draw h1 a,he ▸ X.extreme_draw h1 b,_,⟨a,b⟩,rfl,he,link⟩

include G h0 h1 in
theorem single_corner (ne : d ≠ e) (na : ¬ X.layout.Adj d e) :
    (X.patch d ∩ X.patch e).Subsingleton := by
  intro x hx y hy
  by_contra diff
  have mid : (1/2:ℝ) + 1/2 = 1 := by norm_num
  have pos : (0:ℝ) ≤ 1/2 := by norm_num
  let c := (1/2:ℝ) • x + (1/2:ℝ) • y
  have cc : c ∈ X.patch d ∩ X.patch e :=
    (X.planar_convex h1 d).inter (X.planar_convex h1 e) hx hy pos pos mid
  have a : x ≠ c := by
    intro e
    simp only [c,Prod.ext_iff,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e
    exact diff (Prod.ext (by linarith [e.1]) (by linarith [e.2]))
  have b : y ≠ c := by
    intro e
    simp only [c,Prod.ext_iff,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e
    exact diff (Prod.ext (by linarith [e.1]) (by linarith [e.2]))
  have convex := (X.corner_contact G h0 h1 ne na cc).1
  exact (convex (show x ∈ X.patch d \ {c} from ⟨hx.1,a⟩)
    (show y ∈ X.patch d \ {c} from ⟨hy.1,b⟩) pos pos mid).2 rfl

include G h0 h1 in
theorem strict_corners (ne : d ≠ e) (na : ¬ X.layout.Adj d e) :
    Disjoint (X.patch d) (X.patch e) ∨
      ∃ w, X.patch d ∩ X.patch e = {w} ∧
        Convex ℝ (X.patch d \ {w}) ∧ Convex ℝ (X.patch e \ {w}) ∧
        ∃ P ∈ vertices (X.polygon d) ∩ vertices (X.polygon e),
          X.draw d P = w ∧ X.draw e P = w ∧ X.labels.linked P d e := by
  by_cases a : Disjoint (X.patch d) (X.patch e)
  · exact .inl a
  obtain ⟨w,l,r⟩ := Set.not_disjoint_iff.mp a
  have h : w ∈ X.patch d ∩ X.patch e := ⟨l,r⟩
  exact .inr ⟨w,Set.Subset.antisymm (fun _ k => X.single_corner G h0 h1 ne na k h)
    (Set.singleton_subset_iff.mpr h),X.corner_contact G h0 h1 ne na h⟩

#print axioms strict_corners
#print axioms linked_corner
#print axioms corner_contact
#print axioms single_corner
end FreeNet.Distributed.DividerTree.Slabs.Actual
