import ClearList
namespace PairedInteger
open Complexity ConvexUnfolding Bridge.GateInit ExplicitFile
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary
variable {X : Type} {s : X → Word}

theorem clear_atom {q : X → ℚ} {d : X → ℕ}
    (f : Computes s (fun x => qcode (q x))) (g : Computes s (fun x => digits (d x))) :
    Computes s (fun x => (literal (scaled (d x) (q x))).code) := by
  unfold qcode at f
  have l := quotient_bits g f.snd.snd
  have m := multiply_bits f.snd.fst l
  have zero := l.combine (Computes.const s (digits 0)) (fun a b => [decide (a=b)]) eq_poly
  have sign := zero.choose (Computes.const s [false]) f.fst
  apply ((Computes.const s [false]).cat
    (sign.cat (m.pair (Computes.const s (digits 1))))).change
  intro x
  have sign_eq : (if [decide (digits (d x / (q x).den) = digits 0)].headD false then
      [false] else [decide ((q x).num < 0)]) = [decide (scaled (d x) (q x) < 0)] := by
    by_cases t : digits (d x / (q x).den) = digits 0
    · have h := congrArg ConvexUnfolding.TargetRuntime.BinaryArithmetic.value t
      simp only [digits_value] at h
      have j : scaled (d x) (q x) = 0 := by simp [scaled,h]
      simp [j,t]
    · have h : d x / (q x).den ≠ 0 := fun k => t (congrArg digits k)
      have u : 0 < ((d x / (q x).den : ℕ) : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have j : scaled (d x) (q x) < 0 ↔ (q x).num < 0 := by
        unfold scaled
        rw [← zero_mul ((d x / (q x).den : ℕ) : ℤ), mul_lt_mul_iff_left₀ u,zero_mul]
      simp [t,j]
  rw [sign_eq]
  have eq : (scaled (d x) (q x)).natAbs = (q x).num.natAbs * (d x / (q x).den) :=
    by simp only [scaled,Int.natAbs_mul,Int.natAbs_natCast]
  rw [← eq]
  rfl

theorem clear_vec {v : X → Triple} {d : X → ℕ}
    (f : Computes s (fun x => vcode (v x))) (g : Computes s (fun x => digits (d x))) :
    Computes s (fun x => encodeVec (vec (d x) (v x))) := by
  unfold vcode at f
  exact (clear_atom f.fst g).pair
    ((clear_atom f.snd.fst g).pair (clear_atom f.snd.snd g))

theorem clear_entry {e : X → Entry} {d : X → ℕ}
    (f : Computes s (fun x => ecode (e x))) (g : Computes s (fun x => digits (d x))) :
    Computes s (fun x => encodeSample (ExplicitFile.pair (d x) (e x))) := by
  unfold ecode at f
  exact (clear_vec f.fst g).pair (clear_vec f.snd g)

theorem clear_row {r : X → List Entry} {d : X → ℕ}
    (f : Computes s (fun x => rows (r x))) (g : Computes s (fun x => digits (d x))) :
    Computes s (fun x => pack encodeSample ((r x).map (ExplicitFile.pair (d x)))) := by
  exact mapLists (s:=s) (f:=ecode) (g:=encodeSample) (l:=r) (fun x => ExplicitFile.pair (d x)) f
    (clear_entry (s:=under s ecode) (e:=fun y => y.2) (d:=fun y => d y.1)
      (Computes.inner s (fun _ => ecode)) (g.weaken (fun _ => ecode)))

theorem clear_mesh {m : X → Mesh} (f : Computes s (fun x => mesh (m x))) :
    Computes s (fun x => code (make (m x))) := by
  exact mapLists (s:=s) (g:=pack encodeSample) (f:=rows) (l:=m)
    (fun x => List.map (ExplicitFile.pair (common (m x)))) f
    (clear_row (s:=under s rows) (r:=fun y => y.2) (d:=fun y => common (m y.1))
      (Computes.inner s (fun _ => rows)) ((common_bits f).weaken (fun _ => rows)))

theorem clear_algorithm :
    ∃ u : Word → Word, PolyTime u ∧ ∀ m, u (mesh m) = code (make m) :=
  clear_mesh (m:=id) (Computes.source mesh)

#print axioms clear_algorithm
end PairedInteger
