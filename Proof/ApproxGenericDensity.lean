import ApproxGenericPair
import ApproxStart

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open Filter Topology ExplicitNormal EffectivePlane

def Quad.lifted (s : Boundary) : Quad := ⟨lift s.a,lift s.b,lift s.c,lift s.d⟩

theorem close_twice {x y z : R} {δ ε : ℝ} (a : dist x y < δ) (b : dist y z < ε) :
    dist x z < δ+ε := lt_of_le_of_lt (dist_triangle x y z) (add_lt_add a b)

theorem Quad.within.trans {x y z : Quad} {δ ε : ℝ}
    (a : x.within δ y) (b : y.within ε z) : x.within (δ+ε) z :=
  ⟨close_twice a.1 b.1, close_twice a.2.1 b.2.1,
    close_twice a.2.2.1 b.2.2.1, close_twice a.2.2.2 b.2.2.2⟩

theorem Realizes.retarget {P : Instructions} {T U : Pattern} {s : Boundary} {k : ℕ}
    {δ ε : ℝ} (p : Realizes s δ k T P) (g : T.within ε U) :
    Realizes s (δ+ε) k U P := by
  induction T generalizing P U s with
  | endBranch =>
    cases U with
    | endBranch =>
      cases P with
      | stop => exact p
      | node => contradiction
    | split => contradiction
  | split a b l r L R =>
    cases U with
    | endBranch => contradiction
    | split x y l' r' =>
      cases P with
      | stop => contradiction
      | node z u v =>
        obtain ⟨s₀,s₁,a₀,b₀,l₀,r₀⟩ := p
        obtain ⟨ha,hb,hl,hr⟩ := g
        exact ⟨s₀,s₁,close_twice a₀ ha,close_twice b₀ hb,L l₀ hl,R r₀ hr⟩

theorem common_density (q : Quad) (T U : Pattern) {ε : ℝ} (e : 0 < ε) :
    ∃ (s : Boundary) (k : ℕ) (P Q : Instructions), s.Valid ∧
      (Quad.lifted s).within ε q ∧ Realizes s ε k T P ∧ Realizes s ε k U Q := by
  have hp := half_pos e
  obtain ⟨q',T',U',h,t,u,h₁,h₂⟩ := regular_pair q T U hp
  obtain ⟨s,a,b,c,d,v⟩ := start q'.a q'.b q'.c q'.d
  have hs : Tracks s q' := ⟨a,b,c,d,v⟩
  obtain ⟨P,p⟩ := paired_approximation T' hs h₁
  obtain ⟨Q,r⟩ := paired_approximation U' hs h₂
  have ok : ∀ᶠ i in atTop, (Quad.lifted (s i)).within (ε/2) q' := by
    filter_upwards [Metric.tendsto_nhds.mp a _ hp,Metric.tendsto_nhds.mp b _ hp,
      Metric.tendsto_nhds.mp c _ hp,Metric.tendsto_nhds.mp d _ hp] with i x y z w
    exact ⟨x,y,z,w⟩
  obtain ⟨i,vi,hi,pi,ri⟩ :=
    (v.and (ok.and ((p _ hp).and (r _ hp)))).exists
  refine ⟨s i,i,P i,Q i,vi,?_⟩
  simpa only [add_halves] using And.intro (hi.trans h)
    (And.intro (Realizes.retarget pi t) (Realizes.retarget ri u))

theorem template_density (q : Quad) (T : Pattern) {ε : ℝ} (e : 0 < ε) :
    ∃ (s : Boundary) (k : ℕ) (P : Instructions), s.Valid ∧
      (Quad.lifted s).within ε q ∧ Realizes s ε k T P := by
  obtain ⟨s,k,P,_,v,h,p,_⟩ := common_density q T .endBranch e
  exact ⟨s,k,P,v,h,p⟩

#print axioms common_density
#print axioms template_density

end SaddleMount.TrianglePair.Approx
end
