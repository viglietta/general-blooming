import SolverRelaySections

namespace Bridge.Workspace.Relay
open FiniteDrawing.FiniteZero Thom Sweep Set
open Triangular
noncomputable section
variable {X : Type} {D : Data X} {m : Books D} {a : Live D}
    {d : Sweeps D} {q : Poly}

theorem of_sections (good : Good m a.val) (cap : Menu.Captures (m a.val.x) (D.p a.val.x))
    (nz : q ≠ 0) (sz : q.eval (height a a.val.z) = 0)
    (sw : q.eval (height a a.val.w) = 0)
    (reg : RegularAway (region a.val) (height a) q)
    (h : Sections m d a q) : Chart d (Good m) a := by
  obtain ⟨J,fin,f,band,hit,carry⟩ := choose_lines nz h
  have z : a.val.z ∈ region a.val := ⟨a.val.start,rfl⟩
  have w : a.val.w ∈ region a.val := connectedComponentIn_subset _ _ good.connected
  let pins : Bool → Line a
    | false => Track.single (height a) z
    | true => Track.single (height a) w
  let g := Sum.elim pins f
  have align : Coarse.Aligned q g := by
    rintro (b|j)
    · cases b
      · exact ⟨Band.cut sz,rfl,rfl⟩
      · exact ⟨Band.cut sw,rfl,rfl⟩
    · exact band j
  have covers : Coarse.Sampling q g := by
    intro b lt
    obtain ⟨v,hv,all⟩ := hit b lt
    refine ⟨v,hv,?_⟩
    intro x hx
    obtain ⟨j,e,p⟩ := all x hx
    exact ⟨.inr j,e,p⟩
  have valid : ∀ i, Carries m d a (g i) := by
    rintro (b|j)
    · cases b
      · exact ⟨(ends d a).1,fun _ => good.left⟩
      · exact ⟨(ends d a).2,fun _ => good.right⟩
    · exact carry j
  refine ⟨region a.val,height a,_,g,.inl false,.inl true,rfl,rfl,
    fun i => (valid i).1,?_,?_⟩
  · intro i j u v _ eq
    exact enter a cap ((valid i).2 u) ((valid j).2 v) ((g i).port_mem u) eq
  · exact Coarse.graph (i:=.inl false) (j:=.inl true) nz (compact a)
      (continuous_apply (index a)).continuousOn (samples a) reg align covers
      (Track.single_mem _ z) (Track.single_mem _ w) good.connected

#print axioms of_sections
end
end Bridge.Workspace.Relay
