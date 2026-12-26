import SolverContactRadiusExpanded
import SolverContactRadiusCuts
import SolverAddressTrace

namespace Bridge.Workspace.Envelope
open Complexity FiniteDrawing.FiniteZero Thom Sweep
open Param Param.Address
open Triangular.LocalAxis (Live axis)
open Emit (ones)
noncomputable section

structure Fine {r : Query} (d : SweepData r) (p : Poly)
    (k M N : ℕ) (c : Fin r.n → Polar.Table) : Prop where
  cut : ∀ v, p.eval v = 0 → d.q.eval v = 0
  endpoint : ∀ i v t, p.eval t = 0 → Bivariate d.M d.N (d.g i) v t = 0
  fixed : ∀ i (z : Fin k → ℝ), (∀ j, p.eval (z j) = 0) → Live M N (axis M N (c i) z) →
    ∀ v t, Extremum.twoValue N M (axis M N (c i) z) v t = 0 →
      Bivariate d.M d.N (d.g i) v t = 0

variable {X : Type} {s : X → Word} {r : X → Query}
    {k M N L : X → ℕ} {p : X → Poly} {c : ∀ x, Fin (r x).n → Polar.Table}

theorem prepare (hn : Space s (fun x => ones (r x).n))
    (hp : Space s (fun x => (r x).P.toData.toBits))
    (hh : Space s (fun x => (r x).h.toData.toBits))
    (first : VectorRead s (n:=fun x => (r x).n) (fun x => (r x).src))
    (last : VectorRead s (n:=fun x => (r x).n) (fun x => (r x).dst))
    (h : RootList s p L)
    (src : ∀ x, (p x).eval (altitude (r x) (r x).src) = 0)
    (dst : ∀ x, (p x).eval (altitude (r x) (r x).dst) = 0)
    (hk : Space s (fun x => ones (k x))) (hM : Short s M) (hN : Short s N)
    (hc : AxisAccess s c) :
    ∃ d, Ready s r d ∧ ∀ x, Fine (d x) (p x) (k x) (M x) (N x) (c x) := by
  obtain ⟨B,C,hB,hC,g,hg,nz,samp⟩ := Param.cover hn hp hh
  obtain ⟨H,hH,G,hG,law⟩ := Envelope.axes (c:=c) (g:=g) hn hk hM hN hB hC h hc hg nz
  have samples (x : X) : Samples (r x).P (r x).h (H x) (H x) (G x) := by
    intro v K z hz
    obtain ⟨y,hy,eq⟩ := samp x v z hz
    exact ⟨y,hy,trimmed.mpr fun i => (law x i).ordinary v _ (eq i)⟩
  obtain ⟨q,D,roots,atlas⟩ := Envelope.cuts (g:=G) hn hp hh hH hH hG
    (fun x i => (law x i).live) samples h
  obtain ⟨w,hw,fit⟩ := nodeWidth hn hH roots.degree
  refine ⟨fun x => ⟨H x,H x,D x,q x,G x,(atlas x).1,roots.bound x,
    (atlas x).2 _ (src x),(atlas x).2 _ (dst x),w x,(fit x).le⟩,
    ⟨⟨⟨hw,hH,hH,roots.degree,roots.coeff,hG⟩,hn,hp,hh⟩,first,last⟩,?_⟩
  exact fun x => ⟨(atlas x).2,fun i => (law x i).endpoint,fun i => (law x i).fixed⟩

#print axioms prepare
end
end Bridge.Workspace.Envelope
