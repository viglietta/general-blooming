import ApproxPair

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open Filter Topology ExplicitNormal EffectivePlane

inductive Pattern where
  | endBranch
  | split (x y : R) (left right : Pattern)

def Pattern.regular : Pattern → Quad → Prop
  | .endBranch, _ => True
  | .split x y l r, q => Regular q x y ∧ l.regular (q.left x y) ∧ r.regular (q.right x y)

inductive Instructions where
  | stop
  | node (z : Request) (left right : Instructions)

def Realizes (s : Boundary) (ε : ℝ) (k : ℕ) : Pattern → Instructions → Prop
  | .endBranch, .stop => s.Valid
  | .split x y l r, .node z P Q =>
    z.Small k ∧ Certified s z ∧
    dist (lift (front s z).point) x < ε ∧ dist (lift (back s z).point) y < ε ∧
    Realizes (childA s z) ε k l P ∧ Realizes (childB s z) ε k r Q
  | _, _ => False

theorem paired_approximation (T : Pattern) {s : ℕ → Boundary} {q : Quad}
    (start : Tracks s q) (clean : T.regular q) :
    ∃ P : ℕ → Instructions, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, Realizes (s i) ε i T (P i) := by
  induction T generalizing q s with
  | endBranch =>
    exact ⟨fun _ => .stop,fun _ _ => start.2.2.2.2⟩
  | split x y l r L R =>
    obtain ⟨a,b,c⟩ := clean
    obtain ⟨z,size,ok,h,k⟩ := pair_approx start a
    obtain ⟨P,p⟩ := L h b
    obtain ⟨Q,u⟩ := R k c
    refine ⟨fun i => .node (z i) (P i) (Q i),fun ε e => ?_⟩
    have nx : Tendsto (fun i => lift (front (s i) (z i)).point) atTop (𝓝 x) := h.2.1
    have ny : Tendsto (fun i => lift (back (s i) (z i)).point) atTop (𝓝 y) := h.2.2.2.1
    filter_upwards [ok,Metric.tendsto_nhds.mp nx ε e,Metric.tendsto_nhds.mp ny ε e,
      p ε e,u ε e] with i hi xi yi Pi Qi
    exact ⟨size i,hi,xi,yi,Pi,Qi⟩

theorem paired_density (T : Pattern) {s : ℕ → Boundary} {q : Quad}
    (start : Tracks s q) (clean : T.regular q) {ε : ℝ} (e : 0 < ε) :
    ∃ (i : ℕ) (P : Instructions), Realizes (s i) ε i T P ∧
      dist (lift (s i).a) q.a < ε ∧ dist (lift (s i).b) q.b < ε ∧
      dist (lift (s i).c) q.c < ε ∧ dist (lift (s i).d) q.d < ε := by
  obtain ⟨P,p⟩ := paired_approximation T start clean
  obtain ⟨a,b,c,d,_⟩ := start
  have all := (p ε e).and ((Metric.tendsto_nhds.mp a ε e).and
    ((Metric.tendsto_nhds.mp b ε e).and ((Metric.tendsto_nhds.mp c ε e).and
      (Metric.tendsto_nhds.mp d ε e))))
  exact all.exists.imp (fun i h => ⟨P i,h⟩)

#print axioms paired_approximation
#print axioms paired_density
end SaddleMount.TrianglePair.Approx
end
