import SolverStackStep

namespace Bridge.Workspace.Stack
open Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open Emit (ones ones_length)

def cost (B N : ℕ) := 6*B + 2*N + 6

private theorem frame_bound {B N : ℕ} (b c : Bool) {w d a : Word} (k : Word)
    (hw : w.length ≤ B) (hd : d.length ≤ N) (ha : a.length ≤ B) :
    (frame b c w d a k).length ≤ k.length + cost B N := by
  simp only [frame,List.length_cons,pairWords_length,cost]
  omega

variable {X : Type} (s base : X → Word) (left right : X → X)
    (combine : X → Word → Word → Word)

private theorem small {B N : ℕ} (z : State X) (hw : (s z.x).length ≤ B)
    (hd : z.depth.length ≤ N) (ha : z.saved.length ≤ B) (hr : z.result.length ≤ B) :
    (code s z).length ≤ z.stack.length + cost B N := by
  simp only [code,frame,List.length_cons,pairWords_length,cost]
  omega

def Returns (limit : ℕ) (r k out : Word) : Prop :=
  resume r k = true :: out ∨ ∃ z, resume r k = false :: code s z ∧
    Orbit (code s) (step s base left right combine) limit z out

private theorem finish {limit : ℕ} {r k out : Word} (z : State X)
    (len : (code s z).length ≤ limit)
    (go : step s base left right combine z = resume r k)
    (ret : Returns s base left right combine limit r k out) :
    Orbit (code s) (step s base left right combine) limit z out := by
  rcases ret with e|⟨z',e,h⟩
  · exact .done len (go.trans e)
  · exact .next len (go.trans e) h

theorem run {B N limit : ℕ} (P : ℕ → X → Prop)
    (bl : ∀ n x, P (n+1) x → P n (left x))
    (br : ∀ n x, P (n+1) x → P n (right x))
    (len : ∀ n x, P n x → (s x).length ≤ B ∧ (eval base left right combine n x).length ≤ B)
    (out : Word) (n : ℕ) (x : X) (k : Word) (hx : P n x) (hn : n ≤ N)
    (fit : k.length + (n+1)*cost B N ≤ limit)
    (ret : Returns s base left right combine limit (eval base left right combine n x) k out) :
    Orbit (code s) (step s base left right combine) limit (enter x (ones n) k) out := by
  induction n generalizing x k with
  | zero =>
    have ok := small (B:=B) (N:=N) s (enter x (ones 0) k)
      (len _ _ hx).1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    rw [Nat.one_mul] at fit
    exact finish s base left right combine _ (ok.trans fit) rfl ret
  | succ n ih =>
    have l := bl n x hx
    have r := br n x hx
    have size := (len _ _ hx).1
    let a := eval base left right combine n (left x)
    let b := eval base left right combine n (right x)
    have ha : a.length ≤ B := (len _ _ l).2
    have hb : b.length ≤ B := (len _ _ r).2
    have h1 : (ones (n+1)).length ≤ N := (ones_length _).le.trans hn
    have h0 : (ones n).length ≤ N := (ones_length _).le.trans (by omega)
    have zB : ([] : Word).length ≤ B := Nat.zero_le _
    have zN : ([] : Word).length ≤ N := Nat.zero_le _
    rw [Nat.succ_mul] at fit
    have room : k.length + cost B N ≤ limit := by omega
    have push (j : Word) (e : j.length ≤ k.length + cost B N) :
        j.length + (n+1)*cost B N ≤ limit := by omega
    let join : State X := ⟨x,[],true,true,a,b,k⟩
    have done := finish s base left right combine join
      ((small s join size zN ha hb).trans room) rfl ret
    let kr := frame true true (s x) [] a k
    have fitR := push kr (frame_bound _ _ k size zN ha)
    have rightRun := ih (right x) kr r (by omega) fitR (Or.inr ⟨join,rfl,done⟩)
    let save : State X := ⟨x,ones n,true,false,[],a,k⟩
    have mid : Orbit (code s) (step s base left right combine) limit save out :=
      .next ((small s save size h0 zB ha).trans room) rfl rightRun
    let kl := frame true false (s x) (ones n) [] k
    have fitL := push kl (frame_bound _ _ k size h0 zB)
    have leftRun := ih (left x) kl l (by omega) fitL (Or.inr ⟨save,rfl,mid⟩)
    have beginSize := small s (enter x (ones (n+1)) k) size h1 zB zB
    exact .next (beginSize.trans room) rfl leftRun

#print axioms run
end Bridge.Workspace.Stack
