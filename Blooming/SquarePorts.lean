import SquareModel
import ShellFamily
noncomputable section
namespace SaddleShell.Square
open LeafRef

variable {ι : Type} {n : ℕ} (f : Option ι → Fin (n+1))
    (zero : f none = 0) (inj : Function.Injective f) (sep : ∀ i j, f i + 1 ≠ f j)
    (hn : 0 < n)

include zero inj in
theorem nonzero (i : ι) : f (some i) ≠ 0 := by
  rw [← zero]
  exact fun h => by cases inj h

include zero inj sep in
theorem gap (i : Option ι) (j : ι) (lt : (f i).val < (f (some j)).val) :
    (f i).val + 1 < (f (some j)).val := by
  have ne : (f (some j)).val ≠ (f i).val + 1 :=
    fun h => sep i _ ((next_iff (nonzero f zero inj j)).mpr h).symm
  omega

def ports
    : Ports ι where
  a i := ((f (some i)).val - (1:ℝ))/n
  b i := ((f (some i)).val : ℝ)/n
  left i := by
    have h : (f (some i)).val ≠ 0 := fun e => nonzero f zero inj i (Fin.ext e)
    have l := gap f zero inj sep none i (by rw [zero, Fin.val_zero]; omega)
    rw [zero, Fin.val_zero, zero_add] at l
    exact div_pos (sub_pos.mpr (by exact_mod_cast l)) (by positivity)
  length i := by
    apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mpr
    linarith
  right i := by
    have ne : (f (some i)).val ≠ n := by
      intro he
      apply sep (some i) none
      rw [show f (some i) = Fin.last n from Fin.ext he,Fin.last_add_one,zero]
    rw [div_lt_one (by positivity : 0 < (n:ℝ))]
    exact_mod_cast (by omega : (f (some i)).val < n)
  disjoint i j ne := by
    have d : (f (some i)).val ≠ (f (some j)).val :=
      fun e => ne (Option.some.inj (inj (Fin.ext e)))
    simp only [div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ)),lt_sub_iff_add_lt]
    rcases lt_or_gt_of_ne d with h | h
    · left; exact_mod_cast gap f zero inj sep (some i) j h
    · right; exact_mod_cast gap f zero inj sep (some j) i h

theorem attach (i : ι) (u p : ℝ) :
    edge (f (some i)) u p = (ports f zero inj sep hn).attach i u p := by
  simp only [edge,nonzero f zero inj,ite_false,Ports.attach,ports,Prod.mk.injEq,and_true]
  ring

end SaddleShell.Square
