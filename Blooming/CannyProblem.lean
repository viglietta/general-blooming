import CannySyntax
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas

private def sourceAttribution : String :=
  "Copyright (c) 2026 lean-canny contributors. All rights reserved. Released under Apache 2.0 license as described in the file licenses/CannyLICENSE. Modified for continuous blooming from LeanCanny/Connectivity/Problem.lean at 970f28a5ecefc1327402ade16c068aa4b1b2c183. See licenses/CannyNotice.md for changes."

namespace LeanCanny.Connectivity
open ETR

structure Description where
  dimension : ℕ
  formula : Formula
  deriving DecidableEq, Repr

namespace Description

def WellFormed (d : Description) : Prop := d.formula.arity ≤ d.dimension

def realization (d : Description) : Set (Fin d.dimension → ℝ) :=
  {x | d.formula.Holds (Formula.extend x)}

def Connected (d : Description) : Prop := d.WellFormed ∧ IsPreconnected d.realization

def PathConnected (d : Description) : Prop :=
  d.WellFormed ∧ ∀ x ∈ d.realization, ∀ y ∈ d.realization, JoinedIn d.realization x y

theorem PathConnected.connected {d : Description} (h : d.PathConnected) : d.Connected := by
  refine ⟨h.1, ?_⟩
  by_cases hne : d.realization.Nonempty
  · exact (isPathConnected_iff.mpr ⟨hne, h.2⟩).isConnected.isPreconnected
  · have he : d.realization = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [he]
    exact isPreconnected_empty

end Description

def Denotes (n : ℕ) (p : Formula) (x : Fin n → ℝ) : Prop :=
  p.arity ≤ n ∧ ∀ y : Fin n → ℝ, p.Holds (Formula.extend y) ↔ y = x

theorem Denotes.unique {n : ℕ} {p : Formula} {x y : Fin n → ℝ}
    (hx : Denotes n p x) (hy : Denotes n p y) : x = y :=
  (hy.2 x).mp ((hx.2 x).mpr rfl)

structure PointQuery where
  space : Description
  source : Formula
  target : Formula
  deriving DecidableEq, Repr

namespace PointQuery

def Reachable (q : PointQuery) : Prop :=
  q.space.WellFormed ∧ ∃ x y : Fin q.space.dimension → ℝ,
    Denotes q.space.dimension q.source x ∧ Denotes q.space.dimension q.target y ∧
      JoinedIn q.space.realization x y

theorem reachable_iff {q : PointQuery} {x y : Fin q.space.dimension → ℝ}
    (hx : Denotes q.space.dimension q.source x) (hy : Denotes q.space.dimension q.target y) :
    q.Reachable ↔ q.space.WellFormed ∧ JoinedIn q.space.realization x y := by
  constructor
  · rintro ⟨hw, a, b, ha, hb, hab⟩
    exact ⟨hw, ha.unique hx ▸ hb.unique hy ▸ hab⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, x, y, hx, hy, h⟩

theorem Reachable.symm {q : PointQuery} (h : q.Reachable) :
    ({q with source := q.target, target := q.source} : PointQuery).Reachable := by
  obtain ⟨hw, x, y, hx, hy, hxy⟩ := h
  exact ⟨hw, y, x, hy, hx, hxy.symm⟩

end PointQuery
end LeanCanny.Connectivity
