import PreparedGrid

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open ExplicitNormal EffectivePlane TriangleTree.Deform Quant

namespace Tagged

theorem depth_eq {α : Type} (t : Tagged α) (f h : α → R) :
    depth (t.read f) = depth (t.read h) := by
  induction t with
  | tip => rfl
  | fork x y l r L R => simp only [read,depth,L,R]

end Tagged

namespace Grid
variable {α : Type} {B k p H : ℕ} {f : α → R} {q : α → V}

def allowance (k B p H : ℕ) := budget (k+2) (marginBits B p) (B+3) H

theorem half_step (k : ℕ) : step (k+1) + step (k+1) = step k := by
  rw [step_split,show step 1 = 1/2 by norm_num [step]]
  ring

def Snaps (s : Boundary) (k B p H : ℕ) (f : α → R) (a b c d : α) :=
  s.Valid ∧ s.Small (rootBits (allowance k B p H) (B+2)) ∧
    (Quad.lifted s).within (step k) (Tagged.quad f a b c d) ∧
    ∀ t : Tagged α, t.proper → t.free a → t.free b → t.free c → t.free d →
      depth (t.read f) ≤ H →
      ∃ P, Realizes s (step k) (allowance k B p H) (t.read f) P

theorem Robust.snap (g : Robust (k+1) B p f q)
    {a b c d : α} (hd : Four.distinct (a,b,c,d)) (H : ℕ) :
    ∃ s, Snaps s k B p H f a b c d := by
  let F := lift ∘ q
  have u (i) : len (F i) ≤ (2:ℝ)^(2*(B+2)) := length_bound (g.size i)
  have v : Enclosed (B+2) (Tagged.quad F a b c d) := ⟨u a,u b,u c,u d⟩
  obtain ⟨s,small,init⟩ := initial (allowance k B p H) v
  have h : step (k+2) < step (k+1) := by
    linarith only [step_pos (k+2),half_step (k+1)]
  have m := init.lower (show k+2 ≤ allowance k B p H by unfold allowance Quant.budget; omega)
  have x : (Quad.lifted s).within (step (k+1)) (Tagged.quad F a b c d) :=
    ⟨point_close m.1 h,point_close m.2.1 h,point_close m.2.2.1 h,point_close m.2.2.2.1 h⟩
  have y : (Tagged.quad F a b c d).within (step (k+1)) (Tagged.quad f a b c d) :=
    ⟨g.close a,g.close b,g.close c,g.close d⟩
  refine ⟨s,init.2.2.2.2,small,by simpa only [half_step] using x.trans y,?_⟩
  intro t ht ha hb hc he dep
  have good := g.ready ht hd ha hb hc he
  have dep' : depth (t.read F) ≤ H := by rw [t.depth_eq F f]; exact dep
  obtain ⟨P,hp⟩ := tree (t.read F) good dep' init le_rfl h
  exact ⟨P,by simpa only [allowance,half_step] using Realizes.retarget hp (Tagged.read_close g.close t)⟩

theorem quantitative [Fintype α] (k H : ℕ) (h : ∀ i, ‖f i‖ ≤ 2^B)
    {a b c d : α} (hd : Four.distinct (a,b,c,d)) :
    ∃ s, Snaps s k B (costs (k+1) (Fintype.card α)) H f a b c d := by
  obtain ⟨q,g⟩ := robust_regularize (k+1) h
  exact g.snap hd H

#print axioms quantitative
end Grid
end SaddleMount.TrianglePair.Approx
end
