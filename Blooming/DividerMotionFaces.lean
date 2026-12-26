import DividerMotionActual
import ShellCrease

noncomputable section
namespace SaddleShell.DividerMotion
open Set
variable {ι : Type} {μ t η δ : ℝ} {R : Blueprint ι}

namespace Blueprint.Good
variable (g : R.Good μ η δ)
theorem sized (i : ι) : Panel.Sized (g.plate i).K μ (depth μ) := by
  refine ⟨⟨le_rfl,le_mul_of_one_le_left (sq_nonneg _)
    (le_add_of_nonneg_right (show 0 ≤ μ^4 by positivity))⟩,?_⟩
  intro e he
  change _ < (R.K μ i e).shift
  rw [g.free_shift i e he]
  exact (g.free _).1
end Blueprint.Good

namespace Plate
variable {A : Plate μ t}

def model (A : Plate μ t) (S : Panel.Sized A.K μ t) (C : Corners A.K μ) :
    Model (cell A.K) μ where
  n := A.n
  K := A.K
  F := A.F
  A := C
  k := A.n
  L := A.K
  reference := A.F.fan C 0
  domain := rfl
  outline := C.rim A.F
  incidence _ _ _ _ _ hu hv hp := C.edge_contacts A.F hu hv hp
  t := t
  size := S
  E := A.E

theorem physical_inj (A : Plate μ t) : Function.Injective A.physical :=
  fun _ _ h => Panel.same_place A.thick (A.E.injective h)

theorem physical_mix (A : Plate μ t) (P Q : Point) (u : ℝ) :
    A.physical (mix3 P Q u) = mix3 (A.physical P) (A.physical Q) u := by
  unfold physical
  rw [← A.E.affine]
  apply congrArg A.E.f
  simp only [mix3,placed,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring⟩

namespace Face
variable {P Q : Point}

def region : A.Face → Set Point
  | .front => {P | P ∈ cell A.K ∧ P.2.2 = 0}
  | .back => {P | P ∈ cell A.K ∧ P.2.2 = 1}
  | .strip i _ => {P | OnSide A.K i P.1 P.2.1 P.2.2}

def polygon (l : A.Face) := A.physical '' l.region

theorem within {l : A.Face} (hp : P ∈ l.region) : P ∈ cell A.K := by
  cases l <;> exact hp.1

theorem on_iff (l : A.Face) : P ∈ l.region ↔ ∃ q : A.Mark, q.on l ∧ q.pos = P := by
  constructor
  · intro hp
    cases l with
    | front => exact ⟨⟨P,none,.inl ⟨hp.1,.inl hp.2⟩⟩,⟨rfl,hp.2⟩,rfl⟩
    | back => exact ⟨⟨P,none,.inl ⟨hp.1,.inr hp.2⟩⟩,⟨rfl,hp.2⟩,rfl⟩
    | strip i h =>
      by_cases e : A.fixed = some i
      · exact ⟨⟨P,none,.inr ⟨i,e,hp⟩⟩,⟨hp,.inl ⟨e,rfl⟩⟩,rfl⟩
      exact ⟨⟨P,some i,hp,h,e⟩,⟨hp,.inr ⟨e,rfl⟩⟩,rfl⟩
  rintro ⟨q,hq,rfl⟩
  cases l with
  | front => exact ⟨q.mem,hq.2⟩
  | back => exact ⟨q.mem,hq.2⟩
  | strip i _ => exact hq.1

theorem mem (l : A.Face) : P ∈ l.polygon ↔ ∃ q : A.Mark, q.on l ∧ q.openAt 1 = P := by
  constructor
  · rintro ⟨Z,hz,rfl⟩
    obtain ⟨q,hq,rfl⟩ := (l.on_iff).mp hz
    exact ⟨q,hq,q.start⟩
  rintro ⟨q,hq,rfl⟩
  exact ⟨_,(l.on_iff).mpr ⟨q,hq,rfl⟩,q.start.symm⟩

theorem region_convex (l : A.Face) : Convex ℝ (region l) := by
  intro P hp Q hq a b ha hb he
  have hc : P ∈ cell A.K := by cases l <;> exact hp.1
  have hd : Q ∈ cell A.K := by cases l <;> exact hq.1
  have hm := cell_convex _ hc hd ha hb he
  have hz : (a • P+b • Q).2.2 = a*P.2.2+b*Q.2.2 := rfl
  cases l with
  | front =>
    exact ⟨hm,by rw [hz,show P.2.2 = 0 from hp.2,show Q.2.2 = 0 from hq.2]; ring⟩
  | back =>
    exact ⟨hm,by rw [hz,show P.2.2 = 1 from hp.2,show Q.2.2 = 1 from hq.2]; linarith⟩
  | strip j _ =>
    let I := A.K j
    have hp' : I.slack P.1 P.2.1 P.2.2 = 0 := hp.2
    have hq' : I.slack Q.1 Q.2.1 Q.2.2 = 0 := hq.2
    refine ⟨hm,?_⟩
    change I.slack (a*P.1+b*Q.1) (a*P.2.1+b*Q.2.1) (a*P.2.2+b*Q.2.2) = 0
    unfold Side.slack at *
    linear_combination a*hp'+b*hq'-I.h*he

theorem convex (l : A.Face) : Convex ℝ l.polygon := by
  rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩ a b ha hb he
  refine ⟨mix3 X Y b,mix_in l.region_convex hx hy ⟨hb,by linarith⟩,?_⟩
  rw [A.physical_mix]
  unfold mix3
  rw [show 1-b = a by linarith]
  rfl

theorem triangle (l : A.Face) : HasTriangle l.region → HasTriangle l.polygon := by
  rintro ⟨X,hx,Y,hy,Z,hz,hne,h⟩
  exact ⟨_,⟨X,hx,rfl⟩,_,⟨Y,hy,rfl⟩,_,⟨Z,hz,rfl⟩,fun he => hne (A.physical_inj he),
    fun r he => h r (A.physical_inj (he.trans (A.physical_mix X Y r).symm))⟩

theorem spans (l : A.Face) (S : Panel.Sized A.K μ t) : HasTriangle l.polygon := by
  apply l.triangle
  have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  let M := A.model S A.F.corners
  cases l with
  | front => exact Cuts.base_triangle M h0
  | back => exact Cuts.base_triangle M h1
  | strip j hj =>
    refine ⟨M.A.edge j 0 0,M.A.edge_on M.F j h0 h0,
      M.A.edge j 1 0,M.A.edge_on M.F j h1 h0,
      M.A.edge j 0 1,M.A.edge_on M.F j h0 h1,
      fun he => zero_ne_one (M.A.edge_inj M.F j h0 he),?_⟩
    intro r he
    have hh := congrArg (fun Z : Point => Z.2.2) he
    simp [mix3,Corners.edge] at hh

theorem planar (l : A.Face) : PlanarFace l.polygon := by
  cases l with
  | front =>
    refine A.E.bisector (a := 0) (b := 0) (c := 1) (d := 0)
      (by norm_num) (0,0,0) (by simp) ?_
    intro Z hz
    obtain ⟨P,hp,rfl⟩ := hz
    exact ⟨placed t P,rfl,by simp [placed,show P.2.2 = 0 from hp.2]⟩
  | back =>
    refine A.E.bisector (a := 0) (b := 0) (c := 1) (d := t)
      (by norm_num) (0,0,t) (by simp) ?_
    intro Z hz
    obtain ⟨P,hp,rfl⟩ := hz
    exact ⟨placed t P,rfl,by simp [placed,show P.2.2 = 1 from hp.2]⟩
  | strip j hj =>
    let I := A.K j
    have hh : 0 < (I.a*t)^2+(I.b*t)^2+(-I.shift)^2 := by
      have ht := A.thick
      linarith [congrArg (fun x => x*t^2) I.unit,sq_pos_of_pos ht,sq_nonneg I.shift]
    refine A.E.bisector (d := I.h*t) hh (I.h*I.a,I.h*I.b,0) ?_ ?_
    · simp only
      linear_combination I.h*t*I.unit
    · intro Z hz
      obtain ⟨P,hp,rfl⟩ := hz
      have he : I.slack P.1 P.2.1 P.2.2 = 0 := hp.2
      unfold Side.slack at he
      exact ⟨placed t P,rfl,by simp only [placed]; linear_combination -t*he⟩

end Face
end Plate
#print axioms Plate.Face.mem
#print axioms Plate.Face.planar
#print axioms Plate.Face.spans
end SaddleShell.DividerMotion
