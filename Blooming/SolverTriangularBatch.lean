import SolverTriangularMenu

namespace Bridge.Workspace.Triangular.Menu
open Complexity
noncomputable section

variable {k : ℕ}

def batch (M : ℕ → Menu k) (r c d : ℕ) (bound : ∀ j, (M j).deg ≤ d) : Menu k where
  count := r*c
  deg := d
  eqn j := (M (j/c)).eqn (j%c)
  grid j := (M (j/c)).grid (j%c)
  degree j n lt := ((M (j/c)).degree (j%c) n lt).raise (bound (j/c))
  sample j := (M (j/c)).sample (j%c)

theorem root_batch {M : ℕ → Menu k} {r c d : ℕ} {bound : ∀ j, (M j).deg ≤ d}
    (pos : 0 < c) (size : ∀ j, (M j).count = c) {z : Fin k → ℝ} {a : ℝ} :
    (batch M r c d bound).Root z a ↔ ∃ j < r, (M j).Root z a := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w/c,(Nat.div_lt_iff_lt_mul pos).mpr hw,w%c,
      (Nat.mod_lt w pos).trans_eq (size _).symm,h⟩
  · rintro ⟨j,hj,l,hl,h⟩
    have lt := hl.trans_eq (size j)
    have off : (l+j*c)/c = j := by
      rw [Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt lt,zero_add]
    refine ⟨l+j*c,(Nat.div_lt_iff_lt_mul pos).mp (off.trans_lt hj),?_⟩
    simpa only [batch,off,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt] using h

variable {X : Type} {s : X → Word} {k r c d : X → ℕ}
    {M : ∀ x, ℕ → Menu (k x)}

def Family (s : X → Word) (M : ∀ x, ℕ → Menu (k x)) :=
  ∀ {Y : Type} {v : Y → Word} (x : Y → X) {j : Y → ℕ},
    Space v (fun y => s (x y)) → Short v j → Read v (fun y => M (x y) (j y))

theorem batch_read (hr : Short s r) (hc : Short s c) (hd : Short s d) (h : Family s M)
    (bound : ∀ x j, (M x j).deg ≤ d x) :
    Read s (fun x => batch (M x) (r x) (c x) (d x) (bound x)) := by
  refine ⟨hr.mul hc,hd,?_⟩
  intro Y v x w H u ctx hw hH hu
  have cap := hc.lift x ctx
  exact (h x ctx (hw.div cap)).sample id (Space.id v) (hw.rem cap) hH hu

#print axioms root_batch
#print axioms batch_read
end
end Bridge.Workspace.Triangular.Menu
