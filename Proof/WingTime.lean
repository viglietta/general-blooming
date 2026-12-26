import WingChain

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Wing
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)

def shotCode (z : Shot) :=
  pairWords (ecode (z.frontRay,z.frontNormal))
    (pairWords (vcode z.anchor) (ecode (z.rearRay,z.rearNormal)))

variable {X : Type} {s : X → Word} {p q a b : X → V}

theorem VecQ.castRay (h : VecQ s p) (d : VecQ s q) (f : VecQ s a) (m : VecQ s b) :
    VecQ s (fun i => projectRay (p i) (q i) (a i) (b i)) :=
  h.add (d.smul (((f.sub h).dot m).div (d.dot m)))

theorem shot_time : Computes
    (fun y : Wing.Pair × Shot => pairWords (ecode y.1) (shotCode y.2))
    (fun y => ecode (shoot y.1 y.2)) := by
  let a := fun y : Wing.Pair × Shot => pairWords (ecode y.1) (shotCode y.2)
  have c := Computes.source a
  have p : VecQ a (fun y => y.1.1) := c.fst.fst
  have q : VecQ a (fun y => y.1.2) := c.fst.snd
  have u : VecQ a (fun y => y.2.frontRay) := c.snd.fst.fst
  have v : VecQ a (fun y => y.2.frontNormal) := c.snd.fst.snd
  have w : VecQ a (fun y => y.2.anchor) := c.snd.snd.fst
  have d : VecQ a (fun y => y.2.rearRay) := c.snd.snd.snd.fst
  have m : VecQ a (fun y => y.2.rearNormal) := c.snd.snd.snd.snd
  have t := p.castRay u w v
  exact t.pair (q.castRay d t m)

theorem shot_height {k : ℕ} {z : Shot} (h : (shotCode z).length ≤ k) : z.Small k := by
  simp only [shotCode,ecode,pairWords_length] at h
  exact ⟨v_height (by omega),v_height (by omega),v_height (by omega),
    v_height (by omega),v_height (by omega)⟩

def rayCeiling (j k : ℕ) :=
  let r := 3*j + k*(63*k+22)
  45*(3*j+k*(63*(r+k)+22)+r)+112

theorem shot_bound (v : Wing.Pair) (xs ys : List Shot) :
    (ecode (xs.foldl shoot v)).length ≤
      rayCeiling (ecode v).length (pack shotCode (xs++ys)).length := by
  let k := (pack shotCode (xs++ys)).length
  let j := (ecode v).length
  obtain ⟨len,all⟩ := tail_limit shotCode xs ys (k:=k) le_rfl
  have t : (vcode v.1).length ≤ j ∧ (vcode v.2).length ≤ j := by
    simp only [j,ecode,pairWords_length]; omega
  have m := run_small (v:=v) xs (fun z h => shot_height (all z h))
    (Develop.start (v_height t.1)) (Develop.start (v_height t.2))
  have c := v_length m.1.bound
  have d := v_length m.2.bound
  have x := Nat.mul_le_mul_right (charge k) len
  have y := Nat.mul_le_mul len (show charge (3*j+xs.length*charge k+k) ≤
      charge (3*j+k*charge k+k) by unfold charge at *; omega)
  change _ ≤ rayCeiling j k
  rw [ecode,pairWords_length]
  simp only [rayCeiling,charge] at *
  omega

theorem shots_time {z : X → Wing.Pair} {l : X → List Shot}
    (a : Computes s (fun x => ecode (z x)))
    (b : Computes s (fun x => pack shotCode (l x))) :
    Computes s (fun x => ecode ((l x).foldl shoot (z x))) := by
  have i := Tally.length a
  have k := Tally.length b
  have j := (Tally.const s 3).mul i
  have r := j.add (k.mul (((Tally.const s 63).mul k).add (Tally.const s 22)))
  have f := (j.add (k.mul (((Tally.const s 63).mul (r.add k)).add (Tally.const s 22)))).add r
  have lim := ((Tally.const s 45).mul f).add (Tally.const s 112)
  refine fold_time (u:=shoot) (f:=ecode) (g:=shotCode) (a:=z) (l:=l)
    shot_time a b lim ?_
  intro x xs ys h
  have m := shot_bound (z x) xs ys
  rw [← h] at m
  exact m

theorem shots_program : ∃ u : Word → Word, PolyTime u ∧ ∀ (v : Wing.Pair) (xs : List Shot),
    u (pairWords (ecode v) (pack shotCode xs)) = ecode (xs.foldl shoot v) := by
  let a := fun y : Wing.Pair × List Shot => pairWords (ecode y.1) (pack shotCode y.2)
  obtain ⟨u,p,g⟩ := shots_time (s:=a) (z:=Prod.fst) (l:=Prod.snd)
    (Computes.source a).fst (Computes.source a).snd
  exact ⟨u,p,fun v l => g (v,l)⟩

#print axioms shots_program
end PairedInteger
