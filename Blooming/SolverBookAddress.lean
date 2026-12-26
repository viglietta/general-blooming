import SolverBookDevelopmentTree
import SolverBookDevelopmentRead

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg3 (encodeList_append)
open SectionF.RegisteredIteration
open FiniteDrawing.Compile.Serial (Computes)
open Growth (Rooted)
open Balanced (pack pad)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι : Type} {T : Rooted ι} {i j : ι} {s : Word} {c : ι → Word}

theorem ranks (T : Rooted ι) (i : ι) :
    (climb T i).Nodup ∧ ∀ j ∈ climb T i, T.rank j ≤ T.rank i := by
  by_cases a : i = T.root
  · rw [climb,ite_eq_left a]
    simp
  rw [climb,ite_eq_right a]
  obtain ⟨k,h⟩ := ranks T (T.parent i)
  have b := T.drops i a
  refine ⟨List.nodup_cons.mpr ⟨fun u => b.not_ge (h _ u),k⟩,?_⟩
  intro j m
  rcases List.mem_cons.mp m with rfl|f
  · exact le_rfl
  exact (h _ f).trans b.le
termination_by T.rank i
decreasing_by exact T.drops i a

theorem length (T : Rooted ι) (i : ι) (l : List ι) (a : Function.Bijective l.get) :
    (climb T i).length ≤ l.length := by
  let e := Equiv.ofBijective _ a
  have k := Fintype.card_le_of_injective (e.symm ∘ (climb T i).get)
    (e.symm.injective.comp (List.nodup_iff_injective_get.mp (ranks T i).1))
  simpa only [Fintype.card_fin] using k

theorem code_bound (c : ι → Word) {i : ι} {l : List ι} (h : i ∈ l) :
    (c i).length ≤ (pack c l).length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [Balanced.cons]
    rcases List.mem_cons.mp h with rfl|m
    · omega
    have := ih m
    omega

def cell (s : Word) (c : ι → Word) (i : ι) (l : List ι) :=
  pairWords (pairWords s (c i)) (pack c l)

def width (s n : ℕ) := 2*(2*(2*s+1+n)+1+n*(2*n+1))+1

theorem fits {n : ℕ} (h : ∀ j, (c j).length ≤ n)
    (i : ι) (l : List ι) (m : l.length ≤ n) :
    2*(cell s c i l).length+1 ≤ width s.length n := by
  have d (w : List ι) : (pack c w).length ≤ w.length*(2*n+1) := by
    induction w with
    | nil => simp [pack,encodeList]
    | cons j w ih =>
      rw [Balanced.cons,List.length_cons,Nat.succ_mul w.length (2*n+1)]
      have := h j
      omega
  have a := (d l).trans (Nat.mul_le_mul_right _ m)
  have b := h i
  rw [cell,pairWords_length,pairWords_length,width]
  omega

structure Acts (T : Rooted ι) (s : Word) (c : ι → Word) (u : Word → Word) : Prop where
  fixed : ∀ l, u (cell s c T.root l) = cell s c T.root l
  step : ∀ i, i ≠ T.root → ∀ l, u (cell s c i l) = cell s c (T.parent i) (l++[i])

theorem run {u : Word → Word} (a : Acts T s c u) {n : ℕ} (h : ∀ j, (c j).length ≤ n)
    (k : ℕ) (i : ι) (l : List ι) (w : l.length+k ≤ n) (m : (climb T i).length ≤ k) :
    let b := width s.length n
    iter (Balanced.next u) k (pad (cell s c i l) b) =
      pad (cell s c T.root (l++climb T i)) b := by
  dsimp only
  induction k generalizing i l with
  | zero =>
    by_cases e : i = T.root
    · rw [e,climb,ite_eq_left rfl,List.append_nil]; rfl
    rw [climb,ite_eq_right e,List.length_cons] at m
    omega
  | succ k ih =>
    have b := fits (s:=s) h i l (by omega)
    rw [iter_succ]
    by_cases e : i = T.root
    · subst i
      rw [Balanced.next_ok u _ b (by rw [a.fixed]; exact b),a.fixed]
      exact ih _ _ (by omega) (by rw [climb,ite_eq_left rfl]; simp)
    have d : (l++[i]).length+k ≤ n := by rw [List.length_append,List.length_singleton]; omega
    have t := fits (s:=s) h (T.parent i) (l++[i]) (by omega)
    rw [climb,ite_eq_right e,List.length_cons] at m
    rw [Balanced.next_ok u _ b (by rw [a.step i e]; exact t),a.step i e,
      climb,ite_eq_right e,ih _ _ d (by omega),List.append_assoc,List.singleton_append]

#print axioms run
#print axioms length
end TriangleTree.Book.Development.Address
