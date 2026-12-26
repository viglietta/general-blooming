import DiskGlue

noncomputable section
namespace SurfaceExact.Disk

abbrev Space := ℝ × ℝ × ℝ
abbrev Sphere := Metric.sphere (0 : Space) 1

def size (p : Space) : ℝ := |p.1| + |p.2.1| + |p.2.2|
def height (p : Space) : ℝ := max |p.1| (max |p.2.1| |p.2.2|)
def octa : Set Space := {p | size p = 1}

theorem sphere_height (p : Space) : p ∈ Sphere ↔ height p = 1 := by
  simp only [Sphere,Metric.mem_sphere,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,
    Real.dist_0_eq_abs,height]

private theorem height_le (p : Space) : height p ≤ size p := by
  unfold size height
  have hx := abs_nonneg p.1
  have hy := abs_nonneg p.2.1
  have hz := abs_nonneg p.2.2
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

private theorem size_le (p : Space) : size p ≤ 3 * height p := by
  have x : |p.1| ≤ height p := le_max_left _ _
  have y : |p.2.1| ≤ height p := (le_max_left _ _).trans (le_max_right _ _)
  have z : |p.2.2| ≤ height p := (le_max_right _ _).trans (le_max_right _ _)
  unfold size
  linarith

private def divide (p : Space) (a : ℝ) : Space := (p.1 / a,p.2.1 / a,p.2.2 / a)

private theorem divide_size (p : Space) {a : ℝ} (ha : 0 < a) :
    size (divide p a) = size p / a := by
  simp only [size,divide,abs_div,abs_of_pos ha,add_div]

private theorem divide_height (p : Space) {a : ℝ} (ha : 0 < a) :
    height (divide p a) = height p / a := by
  simp only [height,divide,abs_div,abs_of_pos ha,max_div_div_right ha.le]

private theorem divide_twice (p : Space) {a : ℝ} (ha : 0 < a) :
    divide (divide p a) (1 / a) = p := by
  simp only [divide,div_div_eq_mul_div,div_one,div_mul_cancel₀ _ ha.ne']

private theorem size_pos (p : Sphere) : 0 < size p.val := by
  exact lt_of_lt_of_le (by rw [(sphere_height _).mp p.property]; exact zero_lt_one)
    (height_le p.val)

private theorem height_pos (p : octa) : 0 < height p.val := by
  have e : size p.val = 1 := p.property
  linarith [size_le p.val]

def normalize (p : Sphere) : octa :=
  ⟨divide p.val (size p.val),(divide_size _ (size_pos p)).trans (div_self (size_pos p).ne')⟩

private def restore (p : octa) : Sphere :=
  ⟨divide p.val (height p.val),(sphere_height _).mpr
    ((divide_height _ (height_pos p)).trans (div_self (height_pos p).ne'))⟩

theorem normalize_cont : Continuous normalize := by
  have nz (p : Sphere) : size p.val ≠ 0 := (size_pos p).ne'
  have cs : Continuous (fun p : Sphere => size p.val) := by unfold size; fun_prop
  exact ((continuous_subtypeVal.fst.div cs nz).prodMk
    ((continuous_subtypeVal.snd.fst.div cs nz).prodMk
      (continuous_subtypeVal.snd.snd.div cs nz))).subtype_mk _

theorem normalize_bij : Function.Bijective normalize := by
  have left : Function.LeftInverse restore normalize := by
    intro p
    apply Subtype.ext
    change divide (divide p.val (size p.val)) (height (divide p.val (size p.val))) = p.val
    rw [divide_height _ (size_pos p),(sphere_height _).mp p.property,divide_twice _ (size_pos p)]
  have right : Function.RightInverse restore normalize := by
    intro p
    apply Subtype.ext
    have e : size p.val = 1 := p.property
    change divide (divide p.val (height p.val)) (size (divide p.val (height p.val))) = p.val
    rw [divide_size _ (height_pos p),e,divide_twice _ (height_pos p)]
  exact ⟨left.injective,right.surjective⟩

end SurfaceExact.Disk
