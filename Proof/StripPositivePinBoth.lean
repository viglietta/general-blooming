import StripPositivePinSign

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open FreeNet.Distributed.DividerSpine (Chain Cuts before)
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot cross residual)
open SaddleMount.ExplicitNormal (dot dot_comm dot_sub dot_scale)
open SaddleMount.Strip (value value_smul)
open SaddleMount.Strip.Source (explicit_scale wire radial radial_spec sourceRadius tangentPlane)
open SaddleMount.Strip.Source.Station (Chart cutRaw supportRaw_eq)
open scoped Classical
set_option maxHeartbeats 460000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}

theorem coincident {i w : Tile J} {k l : ℕ} {a : Plane}
    (q : same (edge J i k) (edge J w l))
    (x : ∀ n, value (label J i n) a ≤ 0)
    (y : ∀ n, 0 ≤ value (label J w n) a) :
    (value (edge J i k).1 a = 0 ∧ value (edge J i k).2 a = 0) ∧
    (value (edge J w l).1 a = 0 ∧ value (edge J w l).2 a = 0) := by
  have u : value (edge J i k).1 a ≤ 0 ∧ value (edge J i k).2 a ≤ 0 := ⟨x _,x _⟩
  have v : 0 ≤ value (edge J w l).1 a ∧ 0 ≤ value (edge J w l).2 a := ⟨y _,y _⟩
  rcases q with q|q <;> rw [q] at u ⊢
  · have f := And.intro (le_antisymm u.1 v.1) (le_antisymm u.2 v.2)
    exact ⟨f,f⟩
  have f := le_antisymm u.1 v.2
  have g := le_antisymm u.2 v.1
  exact ⟨⟨f,g⟩,g,f⟩

theorem opposite (x : Vec) (a : Plane) : value x (-a) = -value x a := by
  simp [value,dot];ring

variable (J)
theorem pin_factor (d : Bool) (i : Fin (groups J)) :
    let p : Tile J := .inl (before d i)
    let q : Tile J := .inl (some (d,i))
    (∃ u : ℚ, 0 < u ∧ rimRaw J p (sides J q).1 = u • pinRaw J d i) ∧
    (∃ u : ℚ, 0 < u ∧ -(rimRaw J q (sides J q).2) = u • pinRaw J d i) := by
  let p : Tile J := .inl (before d i)
  let q : Tile J := .inl (some (d,i))
  obtain ⟨_,a,b,e⟩ := incidence J q (by simp [q,Scheme.root])
  change same (edge J p (sides J q).1) (edge J q (sides J q).2) at e
  have x (n : ℕ) := (pin_sign J d i (before d i) n).1 rfl
  have y (n : ℕ) := (pin_sign J d i (some (d,i)) n).2 rfl
  obtain ⟨w,t⟩ := coincident e x y
  obtain ⟨ne,g⟩ := pin_ne J d i
  refine ⟨rim_multiple (before d i) a ne g w.1 w.2 x,?_⟩
  have u : dot (datum J).1 (- (pinRaw J d i)).1 = 0 := by
    rw [show dot (datum J).1 (- (pinRaw J d i)).1 =
      -dot (datum J).1 (pinRaw J d i).1 by simp [dot];ring,g,neg_zero]
  obtain ⟨v,hv,m⟩ := rim_multiple (J:=J) (some (d,i)) b (neg_ne_zero.mpr ne) u
    (by rw [opposite,t.1,neg_zero]) (by rw [opposite,t.2,neg_zero])
    (fun k => by rw [opposite];exact neg_nonpos.mpr (y k))
  exact ⟨v,hv,by rw [m,smul_neg,neg_neg]⟩

theorem pin_both (j : ℕ) (d : Bool) (i : Fin (groups J)) :
    let p : Tile J := .inl (before d i)
    let q : Tile J := .inl (some (d,i))
    series J j d i = tangentPlane (originPlane J j) (rimRaw J p (sides J q).1) (accuracy J j) ∧
    series J j d i = tangentPlane (originPlane J j) (-(rimRaw J q (sides J q).2)) (accuracy J j) := by
  obtain ⟨⟨u,hu,w⟩,⟨v,hv,t⟩⟩ := pin_factor J d i
  rw [pin_axis]
  exact ⟨by rw [w,Socket.tangent_mul hu],by rw [t,Socket.tangent_mul hv]⟩

#print axioms pin_both
end PairedInteger.Strip.Topology
