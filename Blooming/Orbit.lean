import Spin

namespace FreeNet
noncomputable section
variable {E V : Type}
abbrev Pin (E V : Type) := L E ⊕ R V
abbrev Angles (E V : Type) := Pin E V → Spin

def signal (a : State E V) : Pin E V → ℝ
  | .inl l => readL a l
  | .inr k => readR a k

theorem signal_cont (d : Pin E V) : Continuous (fun a : State E V => signal a d) := by
  rcases d with l | k
  · cases l <;> simp only [signal, readL] <;> fun_prop
  · cases k <;> simp only [signal, readR] <;> fun_prop

theorem unpack_signal (a : State E V) :
    bundle (readL a) (readR a) = a := by
  refine Prod.ext rfl (funext fun k => ?_)
  cases k <;> rfl

theorem signal_all {z : ℝ} {a : State E V}
    (h : ∀ i, |a.1.1 i| ≤ z) (b : ∀ j, |a.1.2 j| ≤ z) (w : ∀ k, |a.2 k| ≤ z) :
    ∀ d, |signal a d| ≤ z := by
  rintro (l|k)
  · exact (pair_bounds h b w l .g).1
  · exact (pair_bounds h b w .s k).2

namespace Layout
variable (d : Layout E V)

def dir : Pin E V → SaddleKin.V
  | .inl l => SaddleKin.leftD (d.r^10) (d.A l)
  | .inr k => SaddleKin.rightD (d.r^10) (d.B k)

def q := d.r^27 / 2
theorem qpos : 0 < d.q := half_pos (pow_pos d.small.pos 27)
theorem qsmall : d.q ≤ 1/100 := by unfold q; linarith [d.small.drop 27 0]

def angles (a : State E V) : Angles E V := fun i => Spin.dial (d.dir i) d.q (signal a i)
def decodeA (b : Angles E V) : State E V :=
  bundle (fun l => Spin.read (d.dir (.inl l)) d.q (b (.inl l)))
    (fun k => Spin.read (d.dir (.inr k)) d.q (b (.inr k)))

theorem angles_cont : Continuous d.angles :=
  continuous_pi fun i => (Spin.dial_cont _ _).comp (signal_cont i)

theorem decode_cont : Continuous d.decodeA := by
  unfold decodeA bundle
  have h : ∀ i, Continuous fun b : Angles E V => Spin.read (d.dir i) d.q (b i) :=
    fun i => (Spin.read_cont _ _).comp (continuous_apply i)
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun i => h (.inl (.x i)))
    (continuous_pi fun j => h (.inr (.b j)))) (continuous_pi ?_)
  intro k
  cases k
  · exact h (.inl .s)
  · exact h (.inl .t)
  · exact h (.inl .u)
  · exact h (.inl .v)
  · exact h (.inl .w)
  · exact h (.inr .g)
  · exact h (.inr .p)
  · exact h (.inr .q)

theorem read_signal (b : Angles E V) (i : Pin E V) :
    signal (d.decodeA b) i = Spin.read (d.dir i) d.q (b i) := by
  cases i <;> simp only [decodeA,signal,bundle_L,bundle_R]

theorem axis_bound (i : Pin E V) : SaddleKin.sq (d.dir i) ≤ 3 := by
  have a : 0 < 1/d.r := by have := d.small.pos; positivity
  have z : |(0:ℝ)| ≤ 1/d.r := by rw [abs_zero]; exact a.le
  rcases i with l|k
  · have b := (SaddleMount.Pair.mounted d.small z z (d.ha l).1 (d.ha l).2
      (d.hb .g).1 (d.hb .g).2 full full false).2.1
    simpa only [dir,SaddleKin.sq,SaddleKin.dot,SaddleKin.leftD,SaddleMount.Vector.sq,
      SaddleMount.Pair.axisL,pow_two] using (abs_le.mp b).2
  · have b := (SaddleMount.Pair.mounted d.small z z (d.ha .s).1 (d.ha .s).2
      (d.hb k).1 (d.hb k).2 full full false).2.2
    simpa only [dir,SaddleKin.sq,SaddleKin.dot,SaddleKin.rightD,SaddleMount.Vector.sq,
      SaddleMount.Pair.axisR,pow_two] using (abs_le.mp b).2

def circle (b : Angles E V) := ∀ i, Spin.valid (d.dir i) (b i)
def front (b : Angles E V) := ∀ i, SaddleKin.sq (d.dir i) * (b i).2 ≤ 1
def frontOpen (b : Angles E V) := ∀ i, SaddleKin.sq (d.dir i) * (b i).2 < 1

theorem chart_cancel {b : Angles E V} (h : d.circle b) (hf : d.front b) :
    d.angles (d.decodeA b) = b := by
  funext i
  unfold angles
  rw [read_signal]
  exact Spin.dial_read (h i) d.qpos (hf i)

theorem signal_cancel {a : State E V} (h : ∀ i, |signal a i| ≤ 5) :
    d.front (d.angles a) ∧ d.decodeA (d.angles a) = a := by
  have k := fun i => Spin.small_dial d.qpos d.qsmall (d.axis_bound i) (h i)
  refine ⟨fun i => (k i).1.le, ?_⟩
  have eq : ∀ i, signal (d.decodeA (d.angles a)) i = signal a i := by
    intro i
    rw [read_signal]
    exact (k i).2
  exact (unpack_signal _).symm.trans ((congrArg₂ bundle
    (funext fun i => eq (.inl i)) (funext fun i => eq (.inr i))).trans (unpack_signal a))

theorem front_boundary {b : Angles E V} (h : d.circle b) (hf : d.front b)
    (hb : ClosedBox (d.decodeA b)) : d.frontOpen b := by
  intro i
  have hi := signal_all hb.1 hb.2.1 hb.2.2 i
  rw [read_signal] at hi
  exact lt_of_le_of_ne (hf i) (fun he => hi.not_gt
    (Spin.boundary (h i) d.qpos d.qsmall (d.axis_bound i) he))

end Layout
end
end FreeNet
