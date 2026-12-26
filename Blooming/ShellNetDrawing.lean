import ShellNetCorners

namespace SaddleShell
noncomputable section
open Set Real Relation

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F} {m n : Option ι}
    {P Q : Point} {d e : Cuts.Id F}

namespace Docking
variable (B : Docking A C)

def xy (a : C.Mark m) : ℝ × ℝ := ((B.frame (B.net a)).1,(B.frame (B.net a)).2.2)

theorem xy_eq {a : C.Mark m} {b : C.Mark n} : B.xy a = B.xy b ↔ B.net a = B.net b := by
  constructor
  · intro h
    have h1 : (B.frame (B.net a)).2.1 = 0 := B.release_flat a
    have h2 : (B.frame (B.net b)).2.1 = 0 := B.release_flat b
    exact B.frame.injective (Prod.ext (Prod.mk.inj h).1 (Prod.ext (h1.trans h2.symm)
      (Prod.mk.inj h).2))
  · intro h; simp only [xy,h]

theorem xy_distance {a b : C.Mark m} {l : Cuts.Label F m} (ha : a.on l) (hb : b.on l) :
    dist2 (B.xy a) (B.xy b) = sqDist ((F.panel m).physical a.pos) ((F.panel m).physical b.pos) := by
  have hr := B.final_rigid ha hb 2
  rw [a.at_one,b.at_one,← B.isometry] at hr
  simp only [sqDist,B.release_flat,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hr
  exact hr

open Classical in
def draw (d : Cuts.Id F) (P : Point) : ℝ × ℝ :=
  if h : C.Lies P d then B.xy h.choose else 0

theorem draw_mark {a : C.Mark m} {l : Cuts.Label F m} (ha : a.on l) :
    B.draw ⟨m,l⟩ ((F.panel m).physical a.pos) = B.xy a := by
  have hh : C.Lies ((F.panel m).physical a.pos) ⟨m,l⟩ := ⟨a,ha,rfl⟩
  rw [draw,dite_eq_left hh]
  have he := B.xy_distance hh.choose_spec.1 ha
  rw [hh.choose_spec.2] at he
  simp only [sqDist,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  unfold dist2 at he
  apply Prod.ext
  · nlinarith [sq_nonneg ((B.xy hh.choose).2-(B.xy a).2)]
  · nlinarith [sq_nonneg ((B.xy hh.choose).1-(B.xy a).1)]

theorem planar_rigid (hp : P ∈ C.polygon d) (hq : Q ∈ C.polygon d) :
    dist2 (B.draw d P) (B.draw d Q) = sqDist P Q := by
  rcases d with ⟨m,l⟩
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  rw [B.draw_mark ha,B.draw_mark hb]
  exact B.xy_distance ha hb

theorem planar_exact (safe : A.Safe C (fun _ => π))
    (hp : P ∈ C.polygon d) (hq : Q ∈ C.polygon e) :
    B.draw d P = B.draw e Q ↔ P = Q ∧ C.SameCopy P d e := by
  rcases d with ⟨m,l⟩
  rcases e with ⟨n,k⟩
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  rw [B.draw_mark ha,B.draw_mark hb,B.xy_eq]
  exact B.net_exact safe ha hb

theorem planar_segment (hp : P ∈ C.polygon d) (hq : Q ∈ C.polygon d)
    {s : ℝ} (hs : s ∈ UnitRange) :
    B.draw d (mix3 P Q s) = (1-s) • B.draw d P + s • B.draw d Q := by
  have hz := mix_in (C.polygon_convex _) hp hq hs
  have h1 := B.planar_rigid hz hp
  have h2 := B.planar_rigid hz hq
  have h3 := B.planar_rigid hp hq
  have h0 : dist2 (B.draw d (mix3 P Q s)) ((1-s) • B.draw d P+s • B.draw d Q) = 0 := by
    let R := B.draw d (mix3 P Q s)
    let X := B.draw d P
    let Y := B.draw d Q
    change dist2 R ((1-s) • X + s • Y) = 0
    change dist2 R X = _ at h1
    change dist2 R Y = _ at h2
    change dist2 X Y = _ at h3
    simp only [dist2,sqDist,mix3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] at h1 h2 h3 ⊢
    linear_combination (1-s)*h1+s*h2-s*(1-s)*h3
  generalize B.draw d (mix3 P Q s) = U, (1-s) • B.draw d P+s • B.draw d Q = V at h0 ⊢
  unfold dist2 at h0
  exact Prod.ext (by nlinarith [sq_nonneg (U.2-V.2)]) (by nlinarith [sq_nonneg (U.1-V.1)])

theorem planar_convex (d : Cuts.Id F) : Convex ℝ (B.draw d '' C.polygon d) := by
  rintro _ ⟨P,hp,rfl⟩ _ ⟨Q,hq,rfl⟩ a b ha hb h
  have hs : b ∈ UnitRange := ⟨hb,by linarith⟩
  refine ⟨_,mix_in (C.polygon_convex d) hp hq hs,?_⟩
  rw [B.planar_segment hp hq hs,show 1-b = a by linarith]

end Docking
end
end SaddleShell
