import CompileHull
import CompileBudget

namespace FiniteDrawing.Compile
open Sweep
variable {V U : Type} {n m k b r R : ℕ}

private theorem alternatives_size (g : Fin m → Test U) (a : Fin m → U)
    (hg : ∀ i, (g i).size ≤ r) :
    (any (List.finRange m) (fun i => .both (ne (a i)) (g i))).size ≤ 3 + m * (5+r) := by
  have h := each_size (List.finRange m)
    (fun i => Test.neg (.both (ne (a i)) (g i))) (k:=4+r) (by
      intro i
      have := hg i
      simp only [ne,Test.size]
      omega)
  rw [List.length_finRange,show 1+(4+r) = 5+r by omega] at h
  simp only [any,Test.size]
  omega

private theorem branch_size (a d : Fin m → U) (c f : U) (s : Test U) (g : Fin m → Test U)
    (hr : 1 ≤ r) (hs : s.size ≤ r) (hg : ∀ i, (g i).size ≤ r) :
    (Test.either (.both (allFin m fun i => ge (a i)) (lt c))
      (.either (.both (allFin m fun i => ge (d i)) (lt f))
        (.either s (any (List.finRange m) fun i => .both (ne (a i)) (g i))))).size ≤
      r * (16*(m+1)) := by
  have ha := allFin_size m (fun i => ge (a i)) (k:=2) (fun _ => le_rfl)
  have hd := allFin_size m (fun i => ge (d i)) (k:=2) (fun _ => le_rfl)
  have h := alternatives_size g a hg
  have hm : m ≤ m*r := Nat.le_mul_of_pos_right _ hr
  simp only [lt,Test.size]
  rw [Nat.mul_comm r, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_add] at h
  omega

theorem search_size (A : Fin m → Fin k → Poly V) (C : Fin k → Line V n) :
    (search k A C).size ≤ (16*(m+1))^k := by
  induction k with
  | zero => simp [search,Test.size]
  | succ k ih =>
    rw [search,pow_succ]
    exact branch_size _ _ _ _ _ _ (Nat.one_le_pow _ _ (by omega)) (ih _ _) (fun _ => ih _ _)

theorem graphTest_size (a y : Fin m → Corn V) (P X : Mark V n) :
    (graphTest a y P X).size ≤ 1 + (16*(m+1))^7 := by
  rw [graphTest,Test.size]
  exact Nat.add_le_add_left (search_size _ _) 1

theorem insideTest_size (a : Fin m → Corn V) (P : Mark V n) :
    (insideTest a P).size ≤ 1 + (16*(m+1))^7 :=
  graphTest_size _ _ _ _

private theorem grow {p : Poly V} (hp : short b r p) (h : r ≤ R) : short b R p :=
  ⟨hp.1,hp.2.trans h⟩

private theorem grow_line {p : Line V n} (hp : compact b r p) (h : r ≤ R) :
    compact b R p := ⟨grow hp.1 h,fun i => grow (hp.2 i) h⟩

private theorem as_line {p : Poly V} (hp : short b R p) : compact b R (Line.const (n:=n) p) := by
  have pos (t : Poly V) : 1 ≤ nodes t := by cases t <;> simp [nodes] <;> omega
  exact ⟨hp,fun _ => ⟨Nat.zero_le _,(pos p).trans hp.2⟩⟩

private theorem opp_short {p : Poly V} (hp : short b r p) (h : r+2 ≤ R) :
    short b R p.opp := by
  have := hp.2
  exact ⟨⟨Nat.one_le_pow _ _ (by decide),hp.1⟩,by simp only [Poly.opp,nodes]; omega⟩

private theorem opp_line {p : Line V n} (hp : compact b r p) (h : r+2 ≤ R) :
    compact b R p.opp := ⟨opp_short hp.1 h,fun i => opp_short (hp.2 i) h⟩

theorem rowNext_short {a a' c d : Poly V} (ha : short b r a) (hu : short b r a')
    (hc : short b r c) (hd : short b r d) : short b (5*r+6) (rowNext a a' c d) := by
  constructor
  · exact ⟨ha.1,⟨⟨ha.1,hd.1⟩,⟨Nat.one_le_pow _ _ (by decide),⟨hu.1,hc.1⟩⟩⟩⟩
  have := ha.2
  have := hu.2
  have := hc.2
  have := hd.2
  simp only [rowNext,Poly.sub,Poly.opp,nodes]
  omega

theorem goalNext_compact {a a' : Poly V} {c d : Line V n} (ha : short b r a)
    (hu : short b r a') (hc : compact b r c) (hd : compact b r d) :
    compact b (5*r+6) (goalNext a a' c d) :=
  ⟨rowNext_short ha hu hc.1 hd.1,fun i => rowNext_short ha hu (hc.2 i) (hd.2 i)⟩

theorem search_cover {A : Fin m → Fin k → Poly V} {C : Fin k → Line V n}
    (hA : ∀ i j, short b r (A i j)) (hC : ∀ j, compact b r (C j))
    (hR : 5^k*(r+2) ≤ R) : cover (compact b R) (search k A C) := by
  induction k generalizing r with
  | zero => trivial
  | succ k ih =>
    have hr : r+2 ≤ R := (Nat.le_mul_of_pos_left _ (by positivity)).trans hR
    have drop : 5^k*(r+2) ≤ R :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))).trans hR
    have step : 5^k*(5*r+6+2) ≤ R := by
      rw [pow_succ,Nat.mul_assoc] at hR
      exact (Nat.mul_le_mul_left _ (by omega)).trans hR
    rw [search]
    simp only [cover,lt,ge,ne,any]
    refine ⟨⟨cover_allFin m _ ?_,grow_line (hC 0) (by omega)⟩,
      ⟨cover_allFin m _ ?_,opp_line (hC 0) hr⟩,
      ih (fun i j => hA i j.succ) (fun j => hC j.succ) drop,cover_each _ _ ?_⟩
    · intro i
      exact as_line (grow (hA i 0) (by omega))
    · intro i
      exact as_line (opp_short (hA i 0) hr)
    · intro i
      exact ⟨as_line (grow (hA i 0) (by omega)),
        ih (fun l j => rowNext_short (hA i 0) (hA i j.succ) (hA l 0) (hA l j.succ))
           (fun j => goalNext_compact (hA i 0) (hA i j.succ) (hC 0) (hC j.succ)) step⟩

private theorem row_ok {p q : Tri U} {one : U} {good : U → Prop}
    (hp : good p.1 ∧ good p.2.1 ∧ good p.2.2) (hq : good q.1 ∧ good q.2.1 ∧ good q.2.2)
    (ho : good one) (i : Fin 7) : good (pairRow p q one i) := by
  fin_cases i
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2
  · exact hq.1
  · exact hq.2.1
  · exact hq.2.2
  · exact ho

theorem graphTest_cover {a y : Fin m → Corn V} {P X : Mark V n}
    (ha : ∀ i, short b 1 (a i).1 ∧ short b 1 (a i).2.1 ∧ short b 1 (a i).2.2)
    (hy : ∀ i, short b 1 (y i).1 ∧ short b 1 (y i).2.1 ∧ short b 1 (y i).2.2)
    (hp : compact b 1 P.1 ∧ compact b 1 P.2.1 ∧ compact b 1 P.2.2)
    (hx : compact b 1 X.1 ∧ compact b 1 X.2.1 ∧ compact b 1 X.2.2) :
    cover (compact b (5^7*3)) (graphTest a y P X) := by
  have one : short b 1 (Poly.lit (V:=V) 1) := ⟨Nat.one_le_pow _ _ (by decide),le_rfl⟩
  rw [graphTest,cover]
  exact search_cover (r:=1) (fun i => row_ok (ha i) (hy i) one)
    (row_ok hp hx (as_line one)) le_rfl

theorem insideTest_cover {a : Fin m → Corn V} {P : Mark V n}
    (ha : ∀ i, short b 1 (a i).1 ∧ short b 1 (a i).2.1 ∧ short b 1 (a i).2.2)
    (hp : compact b 1 P.1 ∧ compact b 1 P.2.1 ∧ compact b 1 P.2.2) :
    cover (compact b (5^7*3)) (insideTest a P) := by
  have z : short b 1 (Poly.lit (V:=V) 0) := ⟨Nat.zero_le _,le_rfl⟩
  exact graphTest_cover ha (fun _ => ⟨z,z,z⟩) hp ⟨as_line z,as_line z,as_line z⟩

#print axioms graphTest_cover
#print axioms insideTest_cover
#print axioms search_size
#print axioms graphTest_size
#print axioms goalNext_compact
end FiniteDrawing.Compile
