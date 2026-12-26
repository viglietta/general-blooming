import Hints13
import Mathlib.Tactic.FinCases

namespace SmallLock.Ex13
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem distinct : tab.Unique := by decide +kernel

theorem rows : ∀ i, tab.Local i (facets i) := by
  intro i
  fin_cases i <;> decide +kernel

theorem pairs : ∀ i j, i ≠ j → tab.PairOK i j (cuts0 i j) (cuts1 i j) := by
  intro i
  fin_cases i <;> decide +kernel

end SmallLock.Ex13
