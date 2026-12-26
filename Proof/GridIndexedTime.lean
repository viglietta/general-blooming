import GridIndexedPaths

noncomputable section
namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Wing Approx.Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n k m e B p : X → ℕ} {g : ∀ x, Fin (n x) → V}
  {h : ∀ x, Hub (Fin (n x))} {l r : X → V}
open TriangleTree.Deform
open PairedInteger.Anchored

def measure {n : ℕ} (h : Hub (Fin n)) (g : Fin n → V) (e : ℕ) :=
  magnitude (List.ofFn g) e (h.scale g)

theorem measure_ok {n : ℕ} (h : Hub (Fin n)) (g : Fin n → V) (e : ℕ) (i : Fin n) :
    ‖h.boost g i‖ ≤ 2^(measure h g e) := by
  apply scaled_extent _ (below (x:=h.scale g) le_rfl)
  exact grid_extent _ _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem anchor_time (t : Table s g) (q : Computes s (fun x => hubCode (h x))) (te : Tally s e) :
    Computes s (fun x => digits ((h x).scale (g x))) ∧
    Tally s (fun x => measure (h x) (g x) (e x)) ∧
    Table s (n:=n) (fun x => (h x).grid (g x) Fin.val (e x) (measure (h x) (g x) (e x)) (n x)) := by
  let idx := Computes.num (n:=n)
  let src := Computes.extend s idx
  have a := t.point (a:=fun x => (h x).a) q.fst.fst.fst
  have b := t.point (a:=fun x => (h x).b) q.fst.fst.snd
  have u := t.point (a:=fun x => (h x).x) q.fst.snd.fst
  have w := t.point (a:=fun x => (h x).w) q.fst.snd.snd
  have hd := factor_time b a w u
  have ht : Tally s (fun x => measure (h x) (g x) (e x)) :=
    (Tally.length (te.pair t)).add (Tally.length hd)
  have hv : Tally src (fun y => y.2.val) := Computes.inner s idx
  have hg : Table src (n:=fun y => n y.1) (fun y => g y.1) := t.weaken idx
  have id := Tally.index (s:=src) (m:=fun y => n y.1)
    (a:=fun y => (h y.1).b) (b:=fun y => (h y.1).a)
    (c:=fun y => (h y.1).w) (d:=fun y => (h y.1).x)
    (u:=fun y => y.2) (q.fst.fst.snd.weaken idx) (q.fst.fst.fst.weaken idx)
      (q.fst.snd.snd.weaken idx) (q.fst.snd.fst.weaken idx) hv
  have pl := ((Tally.const s 0).add te).add (Tally.const s 1)
  have kl := t.size.bits.add (Tally.const s 3)
  have S := Q.nat hd
  let z := fun x => (h x).grid (g x) Fin.val (e x) (measure (h x) (g x) (e x)) (n x)
  have v : VecQ src (fun y => z y.1 y.2) := by
    apply (VecQ.anchored ((b.smul S).weaken idx) ((a.smul S).weaken idx)
      ((w.smul S).weaken idx) ((u.smul S).weaken idx)
      ((Table.point (s:=src) (n:=fun y => n y.1) (g:=fun y => g y.1) (a:=fun y => y.2) hg hv).smul (S.weaken idx))
      (ht.weaken idx) (pl.weaken idx) (kl.weaken idx) id).change
    intro y
    simp only [scaled_lift]
    rfl
  refine ⟨hd,ht,?_⟩
  apply (packedRange (code:=vcode) t.size z v).change
  intro x
  rw [range_eq]

theorem precision_time (u : Tally s n) (v : Tally s e) (w : Tally s B) :
    Tally s (fun x => Anchored.precision (n x) (e x) 0 (B x)) :=
  let b := ((Tally.const s 0).add v).add (Tally.const s 1)
  b.add (w.anchorPower b (u.bits.add (Tally.const s 3)))

theorem more_time (u : Tally s B) (v : Tally s p) (w : Tally s k) :
    Tally s (fun x => Hub.more (B x) (p x) (k x)) :=
  let d := u.marginBits v
  let c := Tally.const s 3
  let t := ((w.add d).add c).add (u.add c)
  ((t.add (Tally.const s 1)).add d).add (Tally.const s 6)

theorem bits_time (u : Tally s B) (v : Tally s p) (w : Tally s k) :
    Tally s (fun x => Hub.bits (B x) (p x) (k x)) :=
  more_time u v (more_time u v (more_time u v w))

theorem budget_time (u : Tally s B) (v : Tally s p) (a : Tally s n) (w : Tally s k) :
    Tally s (fun x => Zig.budget (B x) (p x) (n x) (k x)) :=
  let d := u.marginBits v
  let b := u.add (Tally.const s 3)
  let z := (d.add b).add (Tally.const s 8)
  let setup := (((Tally.const s 4).mul d).add ((Tally.const s 2).mul b)).add (Tally.const s 20)
  (w.add (a.mul (z.add z))).add setup

def beginGrid {n : ℕ} (h : Hub (Fin n)) (g : Fin n → V) (e : ℕ) :=
  h.grid g Fin.val e (measure h g e) n
def beginBits {n : ℕ} (h : Hub (Fin n)) (g : Fin n → V) (e m k : ℕ) :=
  let b := measure h g e
  let p := Anchored.precision n e 0 b
  Hub.bits b p (Zig.budget b p m k)

theorem start_time (t : Table s g) (q : Computes s (fun x => hubCode (h x))) (te : Tally s e)
    (tm : Tally s m) (tk : Tally s k) (pl : VecQ s l) (pr : VecQ s r) (high east : Bool) :
    let z := fun x => beginGrid (h x) (g x) (e x)
    let K := fun x => beginBits (h x) (g x) (e x) (m x) (k x)
    Table s (n:=n) z ∧ Tally s K ∧
      BoundaryQ s (fun x => (h x).port (z x) (K x) (l x) (r x) high east) := by
  obtain ⟨_,b,u⟩ := anchor_time (h:=h) t q te
  have p := precision_time t.size te b
  have w := bits_time b p (budget_time b p tm tk)
  exact ⟨u,w,port_time (h:=h) u w pl pr q high east⟩

#print axioms start_time
end PairedInteger.PathList
end
