import SolverTriangularConstruct
import SolverParamBoundary

namespace Bridge.Workspace.Triangular.Symbolic
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero.Boundary
open Bridge.Emit (ones)
open Finset
noncomputable section

theorem stable_space {X : Type} {s : X → Word} {k n d : X → ℕ} {f : X → Term}
    (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hd : Space s (fun x => ones (d x))) (hf : Space s (fun x => (f x).toData.toBits))
    (bound : ∀ x, (f x).toData.size + 2 ≤ 2*d x) :
    ∃ M N q, Short s M ∧ Short s N ∧ Walk.Entries s q ∧ ∀ x,
      (∀ T, Polar.row (k x+1) (M x) (q x) T (N x) ≠ 0) ∧
      Param.Relation (k x) (n x) (d x) (M x) (N x) (f x) (q x) := by
  have hk' := hk.unaryAdd (Space.unaryConst s 1)
  have hn' := hn.unaryAdd (Space.unaryConst s 1)
  have hD := (Short.const s 2).mul (Short.ofUnary hd)
  let rhs := fun x => Syntax.rhs (k x) (n x) (d x) (f x)
  have read : Param.ReadRHS s rhs := by
    intro Y u x i ctx hi
    exact Syntax.rhs_space (hk.lift x ctx) (hn.lift x ctx) (hd.lift x ctx) (hf.lift x ctx) hi
  obtain ⟨p,e,c,A,hp,he,hc,hA,pos,deg,sol⟩ := Param.grid hk' hn' hD read
    (fun x i _ => Syntax.rhs_extend_degree _ _ _ _ i (bound x) _)
  have hL := hD.succ.radixPow (hk'.unaryAdd hn')
  obtain ⟨M,N,q,hM,hN,hq,ok⟩ := construct (p:=p) (e:=e) (c:=c)
    hk' hn' hD hD hL (Short.ofUnary hn) (fun _ => Nat.lt_succ_self _)
    hA (fun x => (pos x).ne') hp he hc deg
  exact ⟨M,N,q,hM,hN,hq,fun x => ⟨(ok x).1,fun T z eq =>
    (ok x).2 T _ (sol x T z eq) (z (n x)) rfl⟩⟩

variable {k n M N d : ℕ} {c : Polar.Table} {f : Term}
    {F : (Fin k → ℝ) → (Fin n → ℝ) → ℝ}

theorem choose_lead {Y : Type} (U : Y → Fin k → ℝ) (a : Y)
    (live : ∀ T, Polar.row (k+1) M c T N ≠ 0) :
    ∃ i ≤ M, ∃ j ≤ N, (∃ x, Param.coeff M c (U x) i j ≠ 0) ∧
      ∀ x, ∀ u ≤ M, ∀ v ≤ N, i < u ∨ i = u ∧ j < v → Param.coeff M c (U x) u v = 0 := by
  classical
  have ne := live (Formula.extend (U a))
  rw [Param.split_row M c (U a) 0 _ (fun i => by simp [Formula.extend])
    (by simp [Formula.extend]) N] at ne
  have first : ∃ i ≤ M, Param.coeff M c (U a) i N ≠ 0 := by
    by_contra! no
    exact ne (sum_eq_zero fun i hi => by rw [no _ (Nat.le_of_lt_succ (mem_range.mp hi)),zero_mul])
  let S := (range (M+1)).filter (fun i => ∃ j ≤ N, ∃ x, Param.coeff M c (U x) i j ≠ 0)
  have mem (i) : i ∈ S ↔ i ≤ M ∧ ∃ j ≤ N, ∃ x, Param.coeff M c (U x) i j ≠ 0 := by simp [S]
  obtain ⟨u,hu,b⟩ := first
  obtain ⟨i,hi,top⟩ := exists_max_image S id ⟨u,(mem u).mpr ⟨hu,N,le_rfl,a,b⟩⟩
  obtain ⟨le,v,hv,w⟩ := (mem i).mp hi
  let R := (range (N+1)).filter (fun j => ∃ x, Param.coeff M c (U x) i j ≠ 0)
  have mem' (j) : j ∈ R ↔ j ≤ N ∧ ∃ x, Param.coeff M c (U x) i j ≠ 0 := by simp [R]
  obtain ⟨j,hj,upper⟩ := exists_max_image R id ⟨v,(mem' v).mpr ⟨hv,w⟩⟩
  refine ⟨i,le,j,((mem' j).mp hj).1,((mem' j).mp hj).2,?_⟩
  intro x r hr s hs above
  by_contra bad
  rcases above with lt|⟨rfl,lt⟩
  · exact lt.not_ge (top r ((mem r).mpr ⟨hr,s,hs,x,bad⟩))
  · exact lt.not_ge (upper s ((mem' s).mpr ⟨hs,x,bad⟩))

theorem fiber {J : Type} [Fintype J] (U : (J → ℝ) → Fin k → ℝ) (cu : Continuous U)
    (ok : ∀ p t x y, f.eval (Syntax.env p t x y) = F p x)
    (cf : Continuous (fun w : (Fin k → ℝ) × (Fin n → ℝ) => F w.1 w.2))
    (pos : ∀ p x, 0 ≤ F p x)
    (rel : Param.Relation k n d M N f c)
    (live : ∀ T, Polar.row (k+1) M c T N ≠ 0) :
    ∃ i ≤ M, ∃ j ≤ N, (∃ x, Param.coeff M c (U x) i j ≠ 0) ∧
      ∀ p ∈ frontier (feasible (fun a => F (U a))), Param.coeff M c (U p) i j = 0 := by
  let g := fun a => Syntax.derivatives k n f (U a)
  let C := fun a => Param.coeff M c (U a)
  have deriv : Partials (fun a => F (U a)) g := fun a => Syntax.partials ok (U a)
  have cont : Continuous (fun w : (J → ℝ) × (Fin n → ℝ) => F (U w.1) w.2) :=
    cf.comp ((cu.comp continuous_fst).prodMk continuous_snd)
  have law (a t x y) (h : System (fun u => F (U u)) d g a t x y) :
      eval2 M N C a t y = 0 := by
    let T := Syntax.env (U a) t x y
    let z := Formula.extend (Syntax.extend x y)
    have he (i) (hi : i < n+1) : z i ^ (2*d+1) =
        (Syntax.rhs k n d f i).eval (Param.concat (k+1) (n+1) T z) := by
      unfold T z
      rw [Param.env_concat,Formula.extend,dite_eq_left hi]
      exact Syntax.rhs_system (U a) t x y ok h ⟨i,hi⟩
    have last : z n = y := by simp [z,Formula.extend,Syntax.extend]
    have eq := rel T z he
    rw [last,Param.split_H M N c (U a) t y T (Syntax.env_low (U a) t x y)
      (Syntax.env_multiplier (U a) t x y)] at eq
    exact eq
  obtain ⟨i,hi,j,hj,ne,above⟩ := choose_lead U 0 live
  refine ⟨i,hi,j,hj,ne,?_⟩
  intro p front
  exact top_coeff (c:=C) (fun a b => (Param.coeff_cont k M c a b).comp cu) hi hj above
    (frontier_relation (fun a => F (U a)) d g cont (fun a => pos (U a)) deriv
      (eval2 M N C) law front)

#print axioms stable_space
#print axioms fiber
end
end Bridge.Workspace.Triangular.Symbolic
