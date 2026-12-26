import ShellCreaseBasis

namespace SaddleShell
noncomputable section
open Set
namespace Crease

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {m : Option ι} {D : Set Point} {N X Y : Point} {p t : ℝ}

def Normal (U : Set Point) (t : ℝ) (N : Point) : Prop :=
  ∀ P ∈ U, ∀ Q ∈ U, N.1*(P.1-Q.1)+N.2.1*(P.2.1-Q.2.1)+N.2.2*t*(P.2.2-Q.2.2)=0

def Horizontal (N : Point) : Prop := N.1 = 0 ∧ N.2.1 = 0

def Lateral (I : Side) (t : ℝ) (N : Point) : Prop :=
  ∃ k : ℝ, N.1 = k*I.a ∧ N.2.1 = k*I.b ∧ k*I.shift + N.2.2*t = 0

def Form (N : Point) : ∀ {m}, Cuts.Label F m → Prop
  | _,.front => Horizontal N
  | _,.rear => Horizontal N
  | m,.side i _ => Lateral ((F.panel m).K i) (F.panel m).t N

theorem read_edge {I : Side} {P Q : Point} (hne : P ≠ Q)
    (hd : P.2.2 = Q.2.2) (hp : I.slack P.1 P.2.1 P.2.2 = 0)
    (hq : I.slack Q.1 Q.2.1 Q.2.2 = 0)
    (hn : N.1*(P.1-Q.1)+N.2.1*(P.2.1-Q.2.1)+N.2.2*t*(P.2.2-Q.2.2)=0) :
    ∃ k : ℝ, N.1 = k*I.a ∧ N.2.1 = k*I.b := by
  rw [hd,sub_self,mul_zero,add_zero] at hn
  unfold Side.slack at hp hq
  rw [hd] at hp
  have hh : I.a*(P.1-Q.1)+I.b*(P.2.1-Q.2.1) = 0 := by linarith
  have he : N.1*I.b-N.2.1*I.a=0 := by
    by_contra h
    apply hne
    refine Prod.ext (mul_left_cancel₀ h ?_) (Prod.ext (mul_left_cancel₀ h ?_) hd)
    · linear_combination I.b * hn - N.2.1 * hh
    · linear_combination N.1 * hh - I.a * hn
  refine ⟨N.1*I.a+N.2.1*I.b,?_,?_⟩
  · linear_combination I.b * he - N.1 * I.unit
  · linear_combination -I.a * he - N.2.1 * I.unit

theorem read_base (M : Model D μ) (hp : p ∈ UnitRange)
    (hn : Normal {P | P ∈ cell M.K ∧ P.2.2 = p} M.t N) : Horizontal N := by
  let j : Fin (M.n+1) := 0
  let G := M.F.fan M.A j
  let Z : Point := (G.X p,G.Y p,p)
  have hz : Z ∈ cell M.K := ⟨hp,fun k => (G.inside k p hp).le⟩
  have ha := M.A.edge_on M.F j (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩) hp
  have hb := M.A.edge_on M.F j (show (1:ℝ) ∈ UnitRange from ⟨zero_le_one,le_rfl⟩) hp
  let P := M.A.edge j 0 p
  let Q := M.A.edge j 1 p
  have hne : P ≠ Q := fun he => zero_ne_one (M.A.edge_inj M.F j hp he)
  obtain ⟨k,hx,hy⟩ := read_edge (I := M.K j) hne rfl ha.2 hb.2
    (hn P ⟨ha.1,rfl⟩ Q ⟨hb.1,rfl⟩)
  have he := hn P ⟨ha.1,rfl⟩ Z ⟨hz,rfl⟩
  rw [hx,hy,show P.2.2 = Z.2.2 from rfl,sub_self,mul_zero,add_zero] at he
  have hi : 0 < (M.K j).slack Z.1 Z.2.1 p := G.inside j p hp
  have hj : (M.K j).slack P.1 P.2.1 p = 0 := ha.2
  have hk : k*(M.K j).slack Z.1 Z.2.1 p = 0 := by
    unfold Side.slack at hj ⊢
    linear_combination he + k * hj
  have h := (mul_eq_zero.mp hk).resolve_right hi.ne'
  exact ⟨by rw [hx,h,zero_mul],by rw [hy,h,zero_mul]⟩

theorem read_side (M : Model D μ) (j : Fin (M.n+1))
    (hn : Normal {P | OnSide M.K j P.1 P.2.1 P.2.2} M.t N) :
    Lateral (M.K j) M.t N := by
  have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  have ha := M.A.edge_on M.F j h0 h0
  have hb := M.A.edge_on M.F j h1 h0
  have hc := M.A.edge_on M.F j h0 h1
  let P := M.A.edge j 0 0
  let Q := M.A.edge j 1 0
  let R := M.A.edge j 0 1
  have hne : P ≠ Q := fun he => zero_ne_one (M.A.edge_inj M.F j h0 he)
  obtain ⟨k,hx,hy⟩ := read_edge (I := M.K j) hne rfl ha.2 hb.2 (hn P ha Q hb)
  refine ⟨k,hx,hy,?_⟩
  have he := hn R hc P ha
  rw [hx,hy,show R.2.2 = 1 from rfl,show P.2.2 = 0 from rfl] at he
  have hi : (M.K j).slack P.1 P.2.1 0 = 0 := ha.2
  have hj : (M.K j).slack R.1 R.2.1 1 = 0 := hc.2
  unfold Side.slack at hi hj
  linear_combination he + k * hj - k * hi

theorem form_of_plane (C : Cuts F) (l : Cuts.Label F m)
    (h : ∀ Z ∈ C.polygon ⟨m,l⟩,
      sqDist Z ((F.panel m).E.f X) = sqDist Z ((F.panel m).E.f Y)) :
    Form (sub3 X Y) l := by
  let M := F.panel m
  have hh : ∀ P ∈ Cuts.region l, sqDist (placed M.t P) X = sqDist (placed M.t P) Y := by
    intro P hp
    have he := h (M.physical P) ((C.lies_iff _).mpr ⟨P,hp,rfl⟩)
    unfold Model.physical at he
    rw [M.E.rigid,M.E.rigid] at he
    exact he
  have hn : Normal (Cuts.region l) M.t (sub3 X Y) := by
    intro P hp Q hq
    have ha := hh P hp
    have hb := hh Q hq
    simp only [sqDist,placed,sub3] at ha hb ⊢
    linarith
  cases l with
  | front => exact read_base M (p := 0) ⟨le_rfl,zero_le_one⟩ hn
  | rear => exact read_base M (p := 1) ⟨zero_le_one,le_rfl⟩ hn
  | side i _ => exact read_side M i hn

end Crease
end
end SaddleShell
