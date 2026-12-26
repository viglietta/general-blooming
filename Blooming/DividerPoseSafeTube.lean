import DividerPoseSafeContinuous

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {r D₀ : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable (Z : Scheme I) (S : Twelve.Scale I r D₀)
open Filter Set Topology
open SaddleShell (sqDist)
namespace Scheme

private theorem tube {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {f : X × (ℝ × ℝ) → ℝ} (hf : Continuous f) (pos : ∀ x ∈ K, 0 < f (x,0)) :
    ∀ᶠ s : ℝ × ℝ in 𝓝 0, ∀ x ∈ K, 0 < f (x,s) := by
  obtain ⟨U,W,_,hw,sub,base,b⟩ := generalized_tube_lemma hk
    (isCompact_singleton (x := (0 : ℝ × ℝ))) (isOpen_lt (continuous_const (y:=(0:ℝ))) hf) (by
      rintro ⟨x,s⟩ ⟨hx,hs⟩
      change s = 0 at hs
      subst s
      exact pos x hx)
  exact Filter.eventually_of_mem (hw.mem_nhds (base rfl)) fun s hs x hx =>
    b (show (x,s) ∈ U ×ˢ W from ⟨sub hx,hs⟩)

private theorem positive {p q : SaddleShell.Point} (ne : p ≠ q) : 0 < sqDist p q := by
  by_contra! h
  apply ne
  unfold sqDist at h
  ext <;> nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2.1-q.2.1),
    sq_nonneg (p.2.2-q.2.2)]

def Apart (A : Angles I) (η : ℝ) (q : Blade I → ℝ) (i j : Tile I) :=
  i ≠ j → ¬ Z.link i j → ¬ Z.link j i →
    ∀ x ∈ Z.zone S i, ∀ y ∈ Z.zone S j,
    η^2 ≤ sqDist (Z.shifted S A q i x) (Z.shifted S A q j y)

def Docked (A : Angles I) (η : ℝ) (q : Blade I → ℝ) (i : Tile I) :=
  i ≠ root I → ∀ x ∈ Z.zone S i, (S.dock.basis (Z.shifted S A q i x)).1 ≤ -η

variable {K : Set (Blade I → ℝ)} (hk : IsCompact K) (ok : ∀ q ∈ K, Front.Stage Z S q)
    {A : ℝ → Angles I} (at0 : A 0 = rest I)
    (hs : ∀ j < 2*groups I, Continuous fun t => (A t).sn j)
    (hc : ∀ j < 2*groups I, Continuous fun t => (A t).cs j)

include hk at0 hs hc

theorem dock_near (i : Tile I) :
    ∀ᶠ s : ℝ × ℝ in 𝓝 0, ∀ q ∈ K, Z.Docked S (A s.1) s.2 q i := by
  by_cases e : i = root I
  · exact Eventually.of_forall (fun _ _ _ ne => (ne e).elim)
  let f : ((Blade I → ℝ) × SaddlePolygon.Point) × (ℝ × ℝ) → ℝ :=
    fun p => -(S.dock.basis (Z.shifted S (A p.2.1) p.1.1 i p.1.2)).1 - p.2.2
  have cont : Continuous f := by
    have g := Z.shifted_cont S (A := fun p : ((Blade I → ℝ) × SaddlePolygon.Point) × (ℝ × ℝ)
      => A p.2.1) (fun j h => (hs j h).comp continuous_snd.fst)
      (fun j h => (hc j h).comp continuous_snd.fst) continuous_fst.fst i continuous_fst.snd
    exact ((S.dock.basis.continuous.comp g).fst.neg).sub continuous_snd.snd
  have pos : ∀ x ∈ K ×ˢ Z.zone S i, 0 < f (x,0) := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    simp only [f,Prod.fst_zero,Prod.snd_zero,at0,Z.at_rest,sub_zero]
    linarith only [Z.off_dock S q e hx]
  refine (tube (hk.prod (Z.zone_compact S i)) cont pos).mono ?_
  intro s h q hq _ x hx
  have g := h (q,x) ⟨hq,hx⟩
  simp only [f] at g
  linarith only [g]

include ok

theorem apart_near (i j : Tile I) :
    ∀ᶠ s : ℝ × ℝ in 𝓝 0, ∀ q ∈ K, Z.Apart S (A s.1) s.2 q i j := by
  by_cases h : i ≠ j ∧ ¬ Z.link i j ∧ ¬ Z.link j i
  · let X := (Blade I → ℝ) × SaddlePolygon.Point × SaddlePolygon.Point
    let f : X × (ℝ × ℝ) → ℝ := fun p =>
      sqDist (Z.shifted S (A p.2.1) p.1.1 i p.1.2.1)
        (Z.shifted S (A p.2.1) p.1.1 j p.1.2.2) - p.2.2^2
    have cont : Continuous f := by
      have g (b : Tile I) {w : X × (ℝ × ℝ) → SaddlePolygon.Point} (hw : Continuous w) :
          Continuous fun p : X × (ℝ × ℝ) => Z.shifted S (A p.2.1) p.1.1 b (w p) :=
        Z.shifted_cont S (A := fun p : X × (ℝ × ℝ) => A p.2.1)
          (fun j e => (hs j e).comp continuous_snd.fst)
          (fun j e => (hc j e).comp continuous_snd.fst) continuous_fst.fst b hw
      have a := g i continuous_fst.snd.fst
      have b := g j continuous_fst.snd.snd
      exact (((((a.fst.sub b.fst).pow 2).add ((a.snd.fst.sub b.snd.fst).pow 2)).add
        ((a.snd.snd.sub b.snd.snd).pow 2))).sub (continuous_snd.snd.pow 2)
    have pos : ∀ x ∈ K ×ˢ Z.zone S i ×ˢ Z.zone S j, 0 < f (x,0) := by
      rintro ⟨q,x,y⟩ ⟨hq,hx,hy⟩
      simp only [f,Prod.fst_zero,Prod.snd_zero,at0,Z.at_rest,zero_pow (by decide : 2 ≠ 0),sub_zero]
      exact positive fun e => (Z.connected S (ok q hq) h.1 hx hy e).elim h.2.1 h.2.2
    refine (tube (hk.prod ((Z.zone_compact S i).prod (Z.zone_compact S j))) cont pos).mono ?_
    intro s u q hq _ _ _ x hx y hy
    exact (sub_pos.mp (u (q,x,y) ⟨hq,hx,hy⟩)).le
  exact Eventually.of_forall fun _ _ _ a b c => (h ⟨a,b,c⟩).elim

theorem clearance :
    ∃ η : ℝ, 0 < η ∧ ∀ σ, |σ| ≤ η → ∀ q ∈ K,
      (∀ i j, Z.Apart S (A σ) η q i j) ∧ (∀ i, Z.Docked S (A σ) η q i) := by
  have a := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    Z.apart_near S hk ok at0 hs hc i j
  have b := eventually_all.mpr fun i => Z.dock_near S hk at0 hs hc i
  obtain ⟨δ,p,g⟩ := Metric.mem_nhds_iff.mp (a.and b)
  refine ⟨δ/2,half_pos p,?_⟩
  intro σ hσ q hq
  have m : (σ,δ/2) ∈ Metric.ball (0:ℝ × ℝ) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simp only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,abs_of_pos (half_pos p)]
    exact ⟨hσ.trans_lt (half_lt_self p),half_lt_self p⟩
  exact ⟨fun i j => (g m).1 i j q hq,fun i => (g m).2 i q hq⟩

#print axioms clearance

end Scheme
end FreeNet.Distributed.Twelve
