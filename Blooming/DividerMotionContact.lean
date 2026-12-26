import DividerMotionBall

noncomputable section
namespace SaddleShell.DividerMotion
open Set Relation

variable {μ t : ℝ} {A B : Plate μ t} {J : Joint}

theorem Plate.Mark.held_of_fixed (p : A.Mark) (hz : p.localAt 0 = placed t p.pos) :
    p.held := by
  cases h : p.mode with
  | none => exact .inl h
  | some k =>
    have e := congrArg (fun P : Point => P.2.2) hz
    simp only [Plate.Mark.localAt,h,Panel.trace,pose,placed,mul_zero,zero_mul] at e
    exact .inr ((mul_eq_zero.mp e.symm).resolve_right A.thick.ne')

theorem Joint.Fit.held (F : J.Fit A B) (p : A.Mark) (q : B.Mark)
    (h : p.openAt 0 = q.openAt 0) : p.held ∧ q.held := by
  have he := congrArg (fun Z => xy (J.frame Z)) h
  unfold Plate.Mark.openAt at he
  rw [F.left,F.right] at he
  have hm : inLeaf J.start (-(B.K F.child).shift) t = (-(A.K F.parent).shift,t) := by
    rw [F.pShift,F.cShift]
    exact J.initial.miter t
  have hv : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  obtain ⟨ha,hb,_⟩ := wedge_contact hm A.thick B.thick
    (Panel.trace_wedge p.mat A.thick hv F.parent F.pThin)
    (Panel.trace_wedge q.mat B.thick hv F.child F.cThin) he
  exact ⟨p.held_of_fixed ha,q.held_of_fixed hb⟩

namespace Tree
variable {ι α : Type*} {T : Tree ι μ t} {i j : ι}

structure Labels (T : Tree ι μ t) (α : Type*) where
  name : ∀ i, (T.plate i).Face → α
  adj : α → α → Prop
  symm : ∀ {a b}, adj a b → adj b a
  front : ∀ i j, T.edge i j → adj (name i .front) (name j .front)
  back : ∀ i j, T.edge i j → adj (name i .back) (name j .back)
  free : ∀ i k h, adj (name i (.strip k h)) (name i .front)
  bridge : ∀ i k h, (T.plate i).fixed = some k → adj (name i (.strip k h)) (name i .back)

namespace Labels
variable (G : T.Labels α) {l : (T.plate i).Face} {k : (T.plate j).Face}
variable {p : (T.plate i).Mark} {q : (T.plate j).Mark} {a b c : α} {X : Point}

def contains (X : Point) (a : α) := ∃ i l, ∃ p : (T.plate i).Mark,
  G.name i l = a ∧ p.on l ∧ p.openAt 1 = X

def hinge (X : Point) (a b : α) := G.adj a b ∧ G.contains X a ∧ G.contains X b
def linked (X : Point) := ReflTransGen (G.hinge X)

theorem sym (h : G.linked X a b) : G.linked X b a := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head ⟨G.symm e.1,e.2.2,e.2.1⟩ ih

theorem step (hp : p.on l) (hq : q.on k) (ha : G.adj (G.name i l) (G.name j k))
    (e : p.openAt 1 = q.openAt 1) : G.linked (p.openAt 1) (G.name i l) (G.name j k) :=
  .single ⟨ha,⟨i,l,p,rfl,hp,rfl⟩,j,k,q,rfl,hq,e.symm⟩

theorem to_front (hp : p.on l) (hz : p.pos.2.2 = 0) :
    G.linked (p.openAt 1) (G.name i l) (G.name i .front) := by
  cases l with
  | front => exact .refl
  | back => exact (zero_ne_one (hz.symm.trans hp.2)).elim
  | strip k h =>
    let x : (T.plate i).Mark := ⟨p.pos,none,.inl ⟨p.mem,.inl hz⟩⟩
    exact G.step hp (show x.on .front from ⟨rfl,hz⟩) (G.free i k h)
      (p.start.trans x.start.symm)

theorem to_back (hp : p.on l) (hz : p.pos.2.2 = 1) (held : p.held) :
    G.linked (p.openAt 1) (G.name i l) (G.name i .back) := by
  have hm := held.resolve_right (by rw [hz]; norm_num)
  cases l with
  | front => exact (zero_ne_one (hp.2.symm.trans hz)).elim
  | back => exact .refl
  | strip k h =>
    have hfix := (hp.2.resolve_right (fun g => by have := g.2; rw [hm] at this; contradiction)).1
    exact G.step hp (show p.on .back from ⟨hm,hz⟩) (G.bridge i k h hfix) rfl

theorem self_front (hz : p.pos.2.2 = 0) : G.contains (p.openAt 1) (G.name i .front) := by
  let x : (T.plate i).Mark := ⟨p.pos,none,.inl ⟨p.mem,.inl hz⟩⟩
  exact ⟨i,.front,x,rfl,⟨rfl,hz⟩,x.start.trans p.start.symm⟩

theorem self_back (hz : p.pos.2.2 = 1) : G.contains (p.openAt 1) (G.name i .back) := by
  let x : (T.plate i).Mark := ⟨p.pos,none,.inl ⟨p.mem,.inr hz⟩⟩
  exact ⟨i,.back,x,rfl,⟨rfl,hz⟩,x.start.trans p.start.symm⟩

theorem opposite (h : T.Safe 0) (hne : i ≠ j) (he : T.edge i j)
    (hp : p.on l) (hq : q.on k) (eq : p.openAt 0 = q.openAt 0) :
    G.linked (p.openAt 1) (G.name i l) (G.name j k) := by
  have H : T.carry 0 p = T.carry 0 q := by simpa only [T.start] using eq
  have ha := T.sloping h p q hne H
  have hb := T.sloping h q p hne.symm H.symm
  have F := T.fit _ _ he
  obtain ⟨hx,hy⟩ := F.held p q eq
  have hc := T.opening h p q ⟨le_rfl,zero_lt_one⟩ eq 1
  unfold carry at H
  rw [T.path_eq _ _ he] at H
  obtain ⟨_,_,_,_,hz,hd⟩ := F.active p q ha hb (h.active _ _ he) (h.shallow _ _ he) H
  rcases hz with hz|hz
  · have hy := hd.symm.trans hz
    have ht := G.sym (G.to_front hq hy)
    have hm := G.self_front hy
    rw [← hc] at ht hm
    exact (G.to_front hp hz).trans (.head ⟨G.front i j he,G.self_front hz,hm⟩ ht)
  · have hb := hd.symm.trans hz
    have ht := G.sym (G.to_back hq hb hy)
    have hm := G.self_back hb
    rw [← hc] at ht hm
    exact (G.to_back hp hz hx).trans (.head ⟨G.back i j he,G.self_back hz,hm⟩ ht)

theorem within {q : (T.plate i).Mark} {k : (T.plate i).Face}
    (hp : p.on l) (hq : q.on k) (eq : p.openAt 0 = q.openAt 0) :
    G.linked (p.openAt 1) (G.name i l) (G.name i k) := by
  obtain ⟨hx,hm,hh⟩ := p.contact q ⟨le_rfl,zero_lt_one⟩ eq
  by_cases hz : p.pos.2.2 = 0
  · have ht := G.sym (G.to_front hq (hx ▸ hz))
    rw [← hh 1] at ht
    exact (G.to_front hp hz).trans ht
  have hm := hm.resolve_right hz
  by_cases hb : p.pos.2.2 = 1 ∧ p.mode = none
  · have ht := G.sym (G.to_back hq (hx ▸ hb.1) (.inl (hm.symm.trans hb.2)))
    rw [← hh 1] at ht
    exact (G.to_back hp hb.1 (.inl hb.2)).trans ht
  have eq : l = k := by
    cases l <;> cases k <;> simp only [Plate.Mark.on] at hp hq
    all_goals first | rfl | grind
  rw [eq]
  exact .refl

theorem exact_path (h : T.Safe 0) (hp : p.on l) (hq : q.on k)
    (eq : p.openAt 0 = q.openAt 0) : p.openAt 1 = q.openAt 1 ∧
      G.linked (p.openAt 1) (G.name i l) (G.name j k) := by
  have hc := T.opening h p q ⟨le_rfl,zero_lt_one⟩ eq 1
  refine ⟨hc,?_⟩
  by_cases hi : i = j
  · subst j
    exact G.within hp hq eq
  by_cases he : T.edge i j
  · exact G.opposite h hi he hp hq eq
  by_cases he' : T.edge j i
  · rw [hc]
    exact G.sym (G.opposite h (Ne.symm hi) he' hq hp eq.symm)
  apply False.elim
  apply T.separated h p q ⟨hi,he,he'⟩
  simpa only [T.start] using eq

theorem net (D : T.Bridge) (h0 : T.Safe 0) (h1 : T.Safe 1)
    (hp : p.on l) (hq : q.on k) (e : D.net p = D.net q) :
    p.openAt 1 = q.openAt 1 ∧ G.linked (p.openAt 1) (G.name i l) (G.name j k) :=
  G.exact_path h0 hp hq ((D.net_exact h0 h1 p q).2.1.mp e)

theorem bloom (D : T.Bridge) (h : ∀ v ∈ UnitRange, T.Safe v)
    (hp : p.on l) (hq : q.on k) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 4)
    (e : D.bloom p u = D.bloom q u) :
    p.openAt 1 = q.openAt 1 ∧ G.linked (p.openAt 1) (G.name i l) (G.name j k) :=
  G.net D (h _ ⟨le_rfl,zero_le_one⟩) (h _ ⟨zero_le_one,le_rfl⟩) hp hq
    ((D.bloom_contact h p q hu).mp e)

end Labels
end Tree
#print axioms Tree.Labels.net
#print axioms Tree.Labels.bloom
end SaddleShell.DividerMotion
