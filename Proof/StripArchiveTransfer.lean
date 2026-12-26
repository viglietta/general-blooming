import StripArchive
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {μ t : ℝ}
  {T : Tree (Tile J) μ t}

namespace Archive
variable (B : Archive T)

variable (A : B.X.data.Attempt Twelve.first Twelve.last) {r : ContactPolicy}

theorem inferred {d e : B.X.layout.Face} {p : Point}
    (hp : p ∈ B.X.polygon d) (hq : p ∈ B.X.polygon e) :
    B.X.net d p = B.X.net e p ↔ ∀ t, A.move d t p = A.move e t p := by
  constructor
  · intro he t
    have u := ((B.X.net_exact (B.folded) (B.flat) hp hq).mp he).2
    clear hq he
    induction u with
    | refl => rfl
    | tail _ hk ih =>
      exact ih.trans (A.keeps _ _ hk.1 _ ((B.X.contains p _).mpr hk.2.1)
        ((B.X.contains p _).mpr hk.2.2) t)
  intro he
  exact (A.finish d p hp).symm.trans ((he Twelve.last).trans (A.finish e p hq))

def atTime : ℝ → Time := Set.projIcc 0 4 (by norm_num)
theorem time_zero : atTime 0 = Twelve.first := Set.projIcc_left _
theorem time_four : atTime 4 = Twelve.last := Set.projIcc_right _

theorem data_mem {p : Point} {d : B.X.layout.Face} (h : p ∈ polygon B.corners d) :
    p ∈ B.X.data.face d := by rw [B.whole] at h; exact h

def lift_attempt (r : ContactPolicy) (ok : ∀ t d e,
    ∀ p ∈ polygon B.corners d, ∀ q ∈ polygon B.corners e,
    A.move d t p = A.move e t q → legal B.corners r d e p q) : Motion B.corners r where
  send d p t := A.move d (atTime t) p
  continuous d p hp := (A.cont d p (B.data_mem hp)).comp continuous_projIcc
  start d p hp := by rw [time_zero]; exact A.start _ _ (B.data_mem hp)
  finish d v hv := by
    rw [time_four]
    exact (A.finish d _ (B.corner_point hv)).trans (B.pair.mp hv).2.symm
  rigid d p hp q hq t _ :=
    A.rigid d (atTime t) p (B.data_mem hp) q (B.data_mem hq)
  retains := by
    intro d e p hp hq eq t _
    rw [B.whole] at hp hq
    rw [time_four,A.finish _ _ hp,A.finish _ _ hq] at eq
    exact (B.inferred A hp hq).mp eq _
  safe d e p hp q hq t _ := ok (atTime t) d e p hp q hq

def to_motion (ok : A.original) (r : ContactPolicy) : Motion B.corners r := by
  apply B.lift_attempt A r
  intro t d e p hp q hq eq
  have a := ok t d e p (B.data_mem hp) q (B.data_mem hq) eq
  cases r with
  | original => exact a
  | openFaces => exact fun h _ => (h e (a.symm ▸ hq)).symm

theorem to_strict (ok : A.original) (h : A.clean) : (B.to_motion A ok r).Strict := by
  intro d e p hp q hq t ht pos
  change A.move d (atTime t) p = A.move e (atTime t) q ↔
    A.move d (atTime 4) p = A.move e (atTime 4) q
  rw [B.whole] at hp hq
  rw [time_four,A.finish d _ hp,A.finish e _ hq]
  apply h (atTime t) _ d e p hp q hq
  rw [atTime,Set.projIcc_of_mem _ ht]
  exact pos

theorem strict_of_motion (M : Motion B.corners r) (ok : M.Strict) :
    (B.attempt_of_corners M).clean := by
  intro t pos d e p hp q hq
  have z := ok d e p ((B.whole d).symm ▸ hp) q ((B.whole e).symm ▸ hq) t t.property pos
  rw [B.terminal_map M d p hp,B.terminal_map M e q hq] at z
  exact z

theorem strict_iff (r : ContactPolicy) :
    ExplicitFile.feasible B.corners r true ↔ B.X.data.Blooms .strict := by
  constructor
  · rintro ⟨M,ok⟩
    exact ⟨B.attempt_of_corners M,B.strict_of_motion M (ok rfl)⟩
  rintro ⟨A,h⟩
  have c := B.X.same (B.folded) (B.flat) A h
  exact ⟨B.to_motion A c r,fun _ => B.to_strict A c h⟩


theorem answer (r : ContactPolicy) (s : Bool) :
    ExplicitFile.feasible B.corners r s ↔ J.canReverse := by
  constructor
  · rintro ⟨M,_⟩
    apply (B.correct .interior).mpr
    rw [← B.X.blooms_static]
    exact ⟨B.attempt_of_corners M,B.clear_of_corners M⟩
  intro u
  have e := (B.correct .strict).mp u
  rw [← B.X.blooms_static] at e
  obtain ⟨M,v⟩ := (B.strict_iff r).mpr e
  exact ⟨M,fun _ => v rfl⟩

#print axioms answer
end Archive
end PairedInteger.Strip.Topology
end
