import QuantRoutes

namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Approx Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (nthWord_polyTime encodeList)
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word}

section
variable {A D : X → Type} {f : ∀ x, A x → Word} {j : ∀ x, D x → Word}
  {l : ∀ x, List (A x)}

theorem each (u : ∀ x, A x → D x)
    (h : Computes s (fun x => pack (f x) (l x)))
    (r : Computes (Computes.extend s f) (fun i => j i.1 (u i.1 i.2))) :
    Computes s (fun x => pack (j x) ((l x).map (u x))) := by
  apply (Computes.many (l:=l) (c:=f) (fun x a => pairWords (j x (u x a)) []) h
    (r.pair (Computes.const _ []))).change
  intro x
  exact pack_rows _ _ _

theorem each_mem (u : ∀ x, A x → D x)
    (h : Computes s (fun x => pack (f x) (l x)))
    (r : Computes (Computes.extend s (A:=fun x => {a // a ∈ l x})
      (fun x i => f x i.val)) (fun i => j i.1 (u i.1 i.2.val))) :
    Computes s (fun x => pack (j x) ((l x).map (u x))) := by
  let c := fun x (i : {a // a ∈ l x}) => f x i.val
  have v : Computes s (fun x => pack (c x) (l x).attach) := by
    apply h.change
    intro x
    simp [pack,c]
  apply (each (j:=j) (f:=c) (l:=fun x => (l x).attach)
    (fun x i => u x i.val) v r).change
  intro x
  simp

theorem flatten_eq {A D : Type} (l : List A) (u : A → List D) (j : D → Word) :
    l.flatMap (fun i => pack j (u i)) = pack j (l.flatMap u) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [pack,List.flatMap_cons,List.map_append,concat] at *
    rw [ih]

theorem flatten (u : ∀ x, A x → List (D x))
    (h : Computes s (fun x => pack (f x) (l x)))
    (r : Computes (Computes.extend s f) (fun i => pack (j i.1) (u i.1 i.2))) :
    Computes s (fun x => pack (j x) ((l x).flatMap (u x))) := by
  apply (Computes.many (l:=l) (c:=f) (fun x a => pack (j x) (u x a)) h r).change
  intro x
  exact flatten_eq _ _ _

end

variable {m : ℕ}
def tag (i : Fin m) := ones i.val

def siteCode (u : Site (Fin m)) :=
  pairWords (pairWords (tag u.a) (tag u.b)) (pairWords (pairWords (tag u.c) (tag u.d))
    (pairWords (tag u.x) (tag u.y)))

def stepCode (i : Site (Fin m) × Bool) := pairWords (siteCode i.1) [i.2]

def addressCode (z : Address (Fin m)) :=
  pairWords (pack stepCode z.path) (pairWords (siteCode z.site) (pairWords [z.capA] [z.capB]))

def rowCode (z : Row (Fin m)) :=
  pairWords (siteCode z.site) (pairWords (pairWords [z.capA] [z.capB])
    (pairWords (boundaryCode z.frame) (pairWords (tripleCode z.f) (tripleCode z.g))))

def vertexCode (z : Fin m × V) := pairWords (tag z.1) (vcode z.2)

def triangleCode (z : Triangle (Fin m)) :=
  pairWords (pairWords (vertexCode z.a) (vertexCode z.b))
    (pairWords (vertexCode z.c) (vcode z.n))

variable {n k N : X → ℕ} {g : ∀ x, Fin (n x) → V}

abbrev Table (s : X → Word) (g : ∀ x, Fin (n x) → V) :=
  Computes s (fun x => pack vcode (List.ofFn (g x)))

theorem Table.point {a : ∀ x, Fin (n x)} (h : Table s g)
    (i : Computes s (fun x => tag (a x))) :
    VecQ s (fun x => g x (a x)) := by
  apply ((h.pair i).map nthWord_polyTime).change
  intro x
  let idx : Fin (List.ofFn (g x)).length := ⟨(a x).val,by simp⟩
  have e := FiniteDrawing.Compile.Indexed.lookup vcode (List.ofFn (g x)) idx
  simpa only [idx,tag,FiniteDrawing.Compile.Serial.addr,List.get_eq_getElem,List.getElem_ofFn,Fin.eta] using e

theorem request {u : ∀ x, Site (Fin (n x))} (t : Table s g) (h : Tally s k)
    (r : Computes s (fun x => siteCode (u x))) :
    RequestQ s (fun x => (u x).request (g x) (k x)) :=
  RequestQ.proposal (t.point r.fst.fst) (t.point r.fst.snd)
    (t.point r.snd.fst.fst) (t.point r.snd.fst.snd)
    (t.point r.snd.snd.fst) (t.point r.snd.snd.snd) h

theorem program {l : ∀ x, List (Site (Fin (n x)) × Bool)} (t : Table s g) (h : Tally s k)
    (r : Computes s (fun x => pack stepCode (l x))) :
    Computes s (fun x => trailCode (commands (g x) (k x) (l x))) := by
  let c := fun x => stepCode (m:=n x)
  let ctx := Computes.extend s c
  have z := Computes.inner s c
  have grid : Table ctx (n:=fun i => n i.1) (fun i => g i.1) := t.weaken c
  have v := request (u:=fun i => i.2.1) grid (h.weaken c) z.fst
  exact each (f:=c) (l:=l) (j:=fun _ => instructionCode)
    (fun x i => ((i.1).request (g x) (k x),i.2)) r (v.pair z.snd)

variable {b : X → Boundary}

theorem evaluate_time {z : ∀ x, Address (Fin (n x))}
    (t : Table s g) (h : Tally s k) (v : BoundaryQ s b)
    (r : Computes s (fun x => addressCode (z x))) (w : Tally s N)
    (len : ∀ x, 2^(z x).path.length ≤ N x) :
    Computes s (fun x => rowCode (evaluate (g x) (k x) (b x) (z x))) := by
  have u := program (l:=fun x => (z x).path) t h r.fst
  have p := request (u:=fun x => (z x).site) t h r.snd.fst
  have q := v.trail (l:=fun x => commands (g x) (k x) (z x).path) u w
    (fun x => by simpa only [commands,List.length_map] using len x)
  exact r.snd.fst.pair (r.snd.snd.pair (q.pair ((q.front p).pair (q.back p))))

set_option maxHeartbeats 490000 in
theorem rows_time {zs : ∀ x, List (Address (Fin (n x)))}
    (t : Table s g) (h : Tally s k) (v : BoundaryQ s b)
    (r : Computes s (fun x => pack addressCode (zs x))) (w : Tally s N)
    (len : ∀ x, ∀ z ∈ zs x, 2^z.path.length ≤ N x) :
    Computes s (fun x => pack rowCode ((zs x).map (evaluate (g x) (k x) (b x)))) := by
  let c := fun x (i : {a // a ∈ zs x}) => addressCode i.val
  let ctx := Computes.extend s c
  have grid : Table ctx (n:=fun i => n i.1) (fun i => g i.1) := t.weaken c
  have row := evaluate_time (s:=ctx) (n:=fun i => n i.1) (z:=fun i => i.2.val)
    (k:=fun i => k i.1) (b:=fun i => b i.1) (N:=fun i => N i.1)
    grid (h.weaken c) (v.weaken c) (Computes.inner s c) (w.weaken c)
    (fun i => len i.1 i.2.val i.2.property)
  exact each_mem (A:=fun x => Address (Fin (n x))) (D:=fun x => Row (Fin (n x)))
    (f:=fun _ => addressCode) (l:=zs) (j:=fun _ => rowCode)
    (fun x => evaluate (g x) (k x) (b x)) r row

#print axioms rows_time
end PairedInteger.PathList
