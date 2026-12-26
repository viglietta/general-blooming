import SurfaceDrawing

noncomputable section
namespace SurfaceExact
open Set
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 5500

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable {ends : E → Finset V} {sides : E → Finset F}


namespace Drawing
variable (D : Drawing ends sides) {e : E} {x y : V}

def midpoint (e : E) : R3 := (1/2 : ℝ) • ∑ v ∈ ends e, D.vertex v

theorem half (n : x ≠ y) (h : ends e = {x,y}) (s : ℝ) :
    mix (D.vertex x) (D.midpoint e) s = mix (D.vertex x) (D.vertex y) (s/2) := by
  rw [midpoint,h,Finset.sum_pair n]
  ext <;> simp [mix] <;> ring

include D in
theorem endpoint (a : Flag ends sides) : ∃ y, a.x ≠ y ∧ ends a.e = {a.x,y} := by
  obtain ⟨x,y,ne,r⟩ := Finset.card_eq_two.mp (D.atlas.ends2 a.e)
  have h := a.hx
  rw [r,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with q|q
  · rw [q]
    exact ⟨y,ne,r⟩
  · rw [q]
    exact ⟨x,ne.symm,r.trans (Finset.pair_comm _ _)⟩

theorem side_mem (a : Flag ends sides) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (f : F) (hf : f ∈ sides a.e) : trace D.vertex D.midpoint a s ∈ D.face f := by
  obtain ⟨y,n,r⟩ := D.endpoint a
  rw [trace,D.half n r]
  exact D.convex f (D.corners _ _ _ a.hx hf) (D.corners _ y _ (by rw [r]; simp) hf)
    (by linarith [hs.2]) (by linarith [hs.1]) (by ring)

theorem touches (a : Flag ends sides) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (pos : 0 < s)
    (f : F) (hf : trace D.vertex D.midpoint a s ∈ D.face f) : f ∈ sides a.e := by
  by_cases h : f = a.f
  · exact h.symm ▸ a.hf
  obtain ⟨y,n,r⟩ := D.endpoint a
  rw [trace,D.half n r] at hf
  obtain ⟨l,k⟩ := D.meet a.f f (Ne.symm h) _ (D.corners _ _ _ a.hx a.hf)
    _ (D.corners _ y _ (by rw [r]; simp) a.hf) (s/2) ⟨by positivity,by linarith [hs.2]⟩ hf
  exact D.identifies a.e _ _ n r f l k

theorem side_boundary (a : Flag ends sides) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Terminal (D.face a.f) (D.center a.f) (trace D.vertex D.midpoint a s) := by
  apply (D.terminal (D.side_mem a hs _ a.hf)).mpr
  intro ex
  obtain ⟨u,v,d,r⟩ := Finset.card_eq_two.mp (D.atlas.sides2 a.e)
  have e (f : F) (hf : f ∈ sides a.e) := ex f (D.side_mem a hs f hf)
  exact d ((e u (by rw [r]; simp)).trans (e v (by rw [r]; simp)).symm)

theorem zero_side (a b : Flag ends sides) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (eq : trace D.vertex D.midpoint a s = trace D.vertex D.midpoint b 0) :
    s = 0 ∧ a.x = b.x := by
  obtain ⟨y,n,r⟩ := D.endpoint a
  unfold trace at eq
  rw [mix_zero] at eq
  have j := D.side_mem a hs _ a.hf
  unfold trace at j
  rw [eq] at j
  rw [D.half n r] at eq
  rcases hs.1.eq_or_lt with z|p
  · rw [← z,zero_div,mix_zero] at eq
    exact ⟨z.symm,D.injective eq⟩
  obtain ⟨l,k⟩ := D.extreme _ _ j _ (D.corners _ _ _ a.hx a.hf)
    _ (D.corners a.e y _ (by rw [r]; simp) a.hf) _ ⟨by positivity,by linarith [hs.2]⟩ eq
  exact (n (D.injective (l.trans k.symm))).elim

theorem parameter {a b : R3} (h : a ≠ b) {s t : ℝ} (e : mix a b s = mix a b t) : s = t := by
  have diff : (s-t) • (a-b) = mix a b t - mix a b s := by ext <;> simp [mix] <;> ring
  rw [e,sub_self] at diff
  exact sub_eq_zero.mp ((smul_eq_zero.mp diff).resolve_right (sub_ne_zero.mpr h))

theorem reverse (a b : R3) (s : ℝ) : mix a b s = mix b a (1-s) := by
  ext <;> simp [mix] <;> ring

end Drawing
end SurfaceExact
