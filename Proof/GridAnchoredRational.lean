import GridAnchoredScale

noncomputable section
namespace PairedInteger.Anchored
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx Grid.Anchored
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open TriangleTree.Deform
open Bridge.Emit (ones)

def adjusted (vs : List V) (a b c d : Fin vs.length) (e B D : ℕ) :=
  cloud B (0+e+1) (vs.length.log2.succ+3) a b c d
    (fun i => (D:ℝ) • lift (vs.get i)) (Grid.Anchored.index a b c d Fin.val)

def restore {α : Type} (D : ℕ) (q : α → V) := fun i => (D:ℚ)⁻¹ • q i

def table {n : ℕ} (q : Fin n → V) := pack vcode ((List.finRange n).map q)

def output {n : ℕ} (D : ℕ) (q : Fin n → V) :=
  pairWords (digits D) (pairWords (table q) (table (restore D q)))

variable {X : Type} {s : X → Word} {vs : X → List V} {a b c d : ∀ x, Fin (vs x).length}
  {e B D : X → ℕ}

theorem adjusted_time (u : Computes s (fun x => pack vcode (vs x)))
    (ha : Tally s (fun x => (a x).val)) (hb : Tally s (fun x => (b x).val))
    (hc : Tally s (fun x => (c x).val)) (hd : Tally s (fun x => (d x).val))
    (he : Tally s e) (ht : Tally s B) (sd : Computes s (fun x => digits (D x))) :
    Computes s (fun x => output (D x) (adjusted (vs x) (a x) (b x) (c x) (d x)
      (e x) (B x) (D x))) := by
  let num := fun x => (vs x).length
  let idx := Computes.num (n:=num)
  let src := Computes.extend s idx
  have h₁ : VecQ s (fun x => (vs x).get (a x)) := packedEntry (i:=a) u ha
  have h₂ : VecQ s (fun x => (vs x).get (b x)) := packedEntry (i:=b) u hb
  have h₃ : VecQ s (fun x => (vs x).get (c x)) := packedEntry (i:=c) u hc
  have h₄ : VecQ s (fun x => (vs x).get (d x)) := packedEntry (i:=d) u hd
  have hv : Tally src (fun y => y.2.val) := Computes.inner s idx
  have hv' : VecQ src (fun y => (vs y.1).get y.2) :=
    packedEntry (s:=src) (xs:=fun y => vs y.1) (i:=fun y => y.2) (u.weaken idx) hv
  have id := Tally.index (s:=src) (m:=fun y => num y.1)
    (a:=fun y => a y.1) (b:=fun y => b y.1) (c:=fun y => c y.1) (d:=fun y => d y.1)
    (u:=fun y => y.2) (ha.weaken idx) (hb.weaken idx) (hc.weaken idx) (hd.weaken idx) hv
  have p := ((Tally.const s 0).add he).add (Tally.const s 1)
  have k := (packedLength u).bits.add (Tally.const s 3)
  have S := Q.nat sd
  let z := fun x => adjusted (vs x) (a x) (b x) (c x) (d x) (e x) (B x) (D x)
  have v : VecQ src (fun y => z y.1 y.2) := by
    apply (VecQ.anchored ((h₁.smul S).weaken idx) ((h₂.smul S).weaken idx)
      ((h₃.smul S).weaken idx) ((h₄.smul S).weaken idx) (hv'.smul (S.weaken idx))
      (ht.weaken idx) (p.weaken idx) (k.weaken idx) id).change
    intro y
    simp only [scaled_lift]
    rfl
  exact sd.pair ((packedRange (code:=vcode) (packedLength u) z v).pair
    (packedRange (code:=vcode) (packedLength u) (fun x => restore (D x) (z x))
      (v.smul (S.inv.weaken idx))))

def denom (vs : List V) (a b c d : Fin vs.length) :=
  factor (vs.get a) (vs.get b) (vs.get c) (vs.get d)

def magnitude (vs : List V) (e D : ℕ) := (gridInput e vs).length + (digits D).length

theorem rational_time (u : Computes s (fun x => pack vcode (vs x)))
    (ha : Tally s (fun x => (a x).val)) (hb : Tally s (fun x => (b x).val))
    (hc : Tally s (fun x => (c x).val)) (hd : Tally s (fun x => (d x).val)) (he : Tally s e) :
    Computes s (fun x =>
      let D := denom (vs x) (a x) (b x) (c x) (d x)
      output D (adjusted (vs x) (a x) (b x) (c x) (d x) (e x) (magnitude (vs x) (e x) D) D)) := by
  have sd := factor_time (packedEntry (i:=a) u ha) (packedEntry (i:=b) u hb)
    (packedEntry (i:=c) u hc) (packedEntry (i:=d) u hd)
  exact adjusted_time (a:=a) (b:=b) (c:=c) (d:=d) u ha hb hc hd he
    ((Tally.length (he.pair u)).add (Tally.length sd)) sd

def rationalInput (vs : List V) (a b c d : Fin vs.length) (e : ℕ) :=
  input vs a b c d e 0

theorem rational_program : ∃ u : Word → Word, PolyTime u ∧
    ∀ (vs : List V) (a b c d : Fin vs.length) (e : ℕ),
      let D := denom vs a b c d
      let B := magnitude vs e D
      u (rationalInput vs a b c d e) = output D (adjusted vs a b c d e B D) := by
  have h := Computes.source Job.code
  have t := rational_time (s:=Job.code) (vs:=Job.values) (a:=Job.a) (b:=Job.b)
    (c:=Job.c) (d:=Job.d) (e:=Job.target) h.fst.snd h.snd.snd.fst.fst h.snd.snd.fst.snd
      h.snd.snd.snd.fst h.snd.snd.snd.snd h.fst.fst
  obtain ⟨u,g,p⟩ := t
  exact ⟨u,g,fun vs a b c d e => p ⟨vs,a,b,c,d,e,0⟩⟩

theorem algorithm_rational : ∃ u : Word → Word, PolyTime u ∧
    ∀ (vs : List V) (a b c d : Fin vs.length) (e : ℕ),
      Four.distinct (a,b,c,d) → Four.test (lift ∘ vs.get) (a,b,c,d) ≠ 0 →
      let D := denom vs a b c d
      let B := magnitude vs e D
      let p := precision vs.length e 0 B
      let j := (digits D).length
      ∃ q, u (rationalInput vs a b c d e) = output D q ∧
        Grid.Robust e B p (fun i => (D:ℝ) • lift (vs.get i)) q ∧
        let z := restore D q
        z a = vs.get a ∧ z b = vs.get b ∧ z c = vs.get c ∧ z d = vs.get d ∧
        (∀ i, dist (lift (z i)) (lift (vs.get i)) < EffectivePlane.step e) ∧
        Grid.margin (p+j) z ∧ (∀ i l, i ≠ l →
          EffectivePlane.step (p+j)^2 ≤ len (lift (z i)-lift (z l))) := by
  obtain ⟨u,h,v⟩ := rational_program
  refine ⟨u,h,?_⟩
  intro vs a b c d e hd ht D B p j
  have pos : 0 < D := factor_pos _ _ _ _
  have lim (i) : ‖(D:ℝ) • lift (vs.get i)‖ ≤ 2^B :=
    scaled_extent (grid_extent e vs _ (List.get_mem vs i)) (below (x:=D) le_rfl)
  have iv := indexed hd Fin.val_injective (fun i => Grid.rank_size i.isLt)
  have fr := (frame_scale ht).mono (show 0 ≤ 0+e+1 by omega)
  let q := adjusted vs a b c d e B D
  have r : Grid.Robust e B p (fun i => (D:ℝ) • lift (vs.get i)) q :=
    precise iv lim fr (by omega)
  obtain ⟨ha,hb,hc,hd⟩ := unchanged iv B fr
  have exact_at (i) (z : lift (q i) = (D:ℝ) • lift (vs.get i)) : restore D q i = vs.get i := by
    rw [←scaled_lift] at z
    have inj : Function.Injective lift := by
      intro x y eq
      simpa only [lift,Prod.ext_iff,Rat.cast_inj] using eq
    rw [restore,inj z,inv_smul_smul₀ (by positivity : (D:ℚ) ≠ 0)]
  exact ⟨q,v vs a b c d e,r,exact_at a ha,exact_at b hb,exact_at c hc,exact_at d hd,
    descaled pos r⟩

#print axioms algorithm_rational
end PairedInteger.Anchored
end
