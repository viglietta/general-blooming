import CannyData
import SolverOrbit

namespace Bridge.Workspace.Parse
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Emit (head_poly tail_poly)
open LeanCanny

def args (xs : List Data) : Word := (xs.map Data.toBits).flatten ++ [true]

theorem toBits (d : Data) : d.toBits = false :: args d.asList := by
  cases d
  rw [Data.toBits_l,Data.l_asList]
  rfl

theorem args_cons (a : Data) (xs : List Data) : args (a :: xs) = a.toBits ++ args xs := by
  simp [args]

private abbrev State := Word × Word × Word

private def code (z : State) := pairWords z.1 (pairWords z.2.1 z.2.2)
private def tick (z : State) :=
  let w := z.1
  let d := z.2.1
  let v := z.2.2
  if d.headD false then
    false :: code (w ++ [v.headD false],if v.headD false then d.tail else true :: d,v.tail)
  else true :: pairWords w v

private theorem tick_space : Space code tick := by
  have w : Space code (fun z => z.1) :=
    (Space.poly firstWord_polyTime).change fun _ => firstWord_pair _ _
  have dv : Space code (fun z => pairWords z.2.1 z.2.2) :=
    (Space.poly secondWord_polyTime).change fun _ => secondWord_pair _ _
  have d : Space code (fun z => z.2.1) :=
    (dv.map firstWord_polyTime).change fun _ => firstWord_pair _ _
  have v : Space code (fun z => z.2.2) :=
    (dv.map secondWord_polyTime).change fun _ => secondWord_pair _ _
  have t : Space code (fun _ => [true]) := Space.poly (const_poly _)
  have f : Space code (fun _ => [false]) := Space.poly (const_poly _)
  have bit := v.map (head_poly polyTime_id)
  have dep := bit.cond (d.map (tail_poly polyTime_id)) (t.cat d)
  exact (d.map (head_poly polyTime_id)).cond
    (f.cat ((w.cat bit).pair (dep.pair (v.map (tail_poly polyTime_id)))))
    (t.cat (w.pair v))

private def budget (w d v : Word) := 2*w.length + 2*d.length + 4*v.length + 2

private theorem live {w d v : Word} {n : ℕ} (h : budget w d v ≤ n) :
    (code (w,d,v)).length ≤ n := by
  simp only [code,pairWords_length]
  unfold budget at h
  omega

private theorem consume (a : Data) {n : ℕ} {o : Word} (w d v : Word)
    (h : budget w (true::d) (args a.asList ++ v) ≤ n)
    (tail : Orbit code tick n (w ++ args a.asList,d,v) o) :
    Orbit code tick n (w,true::d,args a.asList ++ v) o := by
  induction a using Data.inductionL generalizing w d v with
  | nil => exact .next (live h) rfl tail
  | cons a xs ha hs =>
    simp only [Data.l_asList,args_cons,toBits,List.cons_append,List.append_assoc] at h tail ⊢
    have next := hs (w ++ false :: args a.asList) d v (by
      simp only [Data.l_asList,budget,List.length_cons,List.length_append] at h ⊢
      omega) (by simpa only [Data.l_asList,List.append_assoc,List.cons_append] using tail)
    have first := ha (w ++ [false]) (true::d) (args xs ++ v) (by
      simp only [budget,List.length_cons,List.length_nil,List.length_append] at h ⊢
      omega) (by simpa only [Data.l_asList,List.append_assoc,List.cons_append,List.nil_append] using next)
    exact .next (live h) rfl first

private def start (w : Word) : State :=
  if w.headD false then (Data.empty.toBits,[],w) else ([false],[true],w.tail)

private theorem boot : Space args (fun xs => code (start (args xs))) := by
  have a := pair_poly (const_poly Data.empty.toBits) (pair_poly (const_poly []) polyTime_id)
  have b := pair_poly (const_poly [false]) (pair_poly (const_poly [true]) (tail_poly polyTime_id))
  apply (Space.poly (cond_poly polyTime_id a b)).change
  intro xs
  unfold start
  split <;> rfl

def result (xs : List Data) := pairWords (xs.head?.getD Data.empty).toBits (args xs.tail)

theorem split_space : Space args result := by
  have bound := ((PolynomialBound.constant 4).mul PolynomialBound.identity).add
    (PolynomialBound.constant 6)
  refine repeat_space_boot tick_space (fun xs => start (args xs)) result boot bound ?_
  intro xs
  cases xs with
  | nil =>
    apply Orbit.done
    · change (code (Data.empty.toBits,[],[true])).length ≤ 4*1 + 6
      simp [code,pairWords_length,Data.length_toBits]
    · rfl
  | cons a xs =>
    rw [args_cons,toBits]
    apply consume a [false] [] (args xs)
    · simp only [budget,List.length_append,List.length_cons,List.length_nil]
      omega
    · apply Orbit.done
      · simp only [code,pairWords_length,List.length_append,List.length_cons,List.length_nil]
        omega
      · simp [tick,result,toBits]

theorem first : Space args (fun xs => (xs.head?.getD Data.empty).toBits) :=
  (split_space.map firstWord_polyTime).change fun _ => firstWord_pair _ _
theorem rest : Space args (fun xs => args xs.tail) :=
  (split_space.map secondWord_polyTime).change fun _ => secondWord_pair _ _

#print axioms split_space
end Bridge.Workspace.Parse
