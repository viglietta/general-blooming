import SolverNestedGate

namespace Bridge.Workspace.Descent.Network
open Complexity SourceSpace
open Emit (ones)
noncomputable section
variable {X : Type} {G : Network X}

def plan (h : Effective G) : Plan G.Frame where
  code := G.encode
  child := Frame.child
  gate := Frame.gate
  result := Frame.result
  rank := Frame.rank
  room := fun q => capacity (G.cap q.x)
  rule := Frame.rule
  base := Frame.base
  down := Frame.down
  fits := G.fits
  stays := fun q b => Nat.add_le_add_right (Nat.mul_le_mul_left _ (q.cap_le b)) _
  next := child_space h
  read := gate_space h

theorem solve (h : Effective G)
    {Y : Type} {u : Y → Word} {x : Y → X}
    (hx : Space u (fun y => G.code (x y)))
    {depth room : Y → ℕ}
    (hd : Space u (fun y => ones (depth y))) (hr : Space u (fun y => ones (room y)))
    (high : ∀ y, G.rank (x y) ≤ depth y) (bound : ∀ y, G.cap (x y) ≤ room y) :
    Space u (fun y => [G.value (x y)]) := by
  have budget (y : Y) : (G.init (x y)).rank ≤ depth y * ((room y + 1) * (room y + 1)) := by
    apply (G.init (x y)).rank_bound.trans
    have a := Nat.succ_le_succ (bound y)
    exact Nat.mul_le_mul (high y) (Nat.mul_le_mul a a)
  obtain ⟨c,k,le⟩ := hr.length
  have p := ((PolynomialBound.constant 9).mul (PolynomialBound.power c k)).add
    (PolynomialBound.constant 4)
  have fast := (plan h).space (fun y => G.init (x y))
    (fun y => depth y * ((room y + 1) * (room y + 1))) (init_space h hx)
    (hd.unaryMul (hr.unarySucc.unaryMul hr.unarySucc)) budget p (by
      intro y
      change capacity (G.cap (x y)) ≤ 9 * powerBound c k (u y).length + 4
      have lt : room y ≤ powerBound c k (u y).length := by
        simpa only [Emit.ones_length] using le y
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 ((bound y).trans lt)) 4)
  apply fast.change
  intro y
  exact congrArg (fun b => [b]) (G.init_result _)

#print axioms solve
end
end Bridge.Workspace.Descent.Network
