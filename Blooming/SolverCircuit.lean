import SolverBranch
import SolverResidue

namespace Bridge.Workspace.Circuit
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Controller (value)
open Emit (ones)

variable {X : Type} (s : X → Word) (base : X → ℤ) (left right : X → X)
    (product : X → Bool)

def eval : ℕ → X → ℤ
  | 0, x => base x
  | n+1, x =>
    if product x then eval n (left x) * eval n (right x)
    else eval n (left x) + eval n (right x)

private abbrev Query (X : Type) := X × {w : Word // 0 < value w}

private def code (q : Query X) := pairWords (s q.1) q.2.val
private def modulus (q : Query X) := value q.2.val
private def child (f : X → X) (q : Query X) : Query X := (f q.1,q.2)
private def leaf (q : Query X) := reduced (base q.1) (modulus q)
private def gate (q : Query X) (a b : ℕ) :=
  (if product q.1 then a*b else a+b) % modulus q

private theorem correct (n : ℕ) (q : Query X) :
    Branch.eval (leaf base) (child left) (child right) (gate product) n q =
      reduced (eval base left right product n q.1) (modulus q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Branch.eval,ih,ih,eval]
    simp only [gate,child,modulus]
    cases product q.1
    · exact reduced_add _ _ q.2.property
    · exact reduced_mul _ _ q.2.property

private theorem context : Space (code s) (fun q => s q.1) :=
  (Space.poly firstWord_polyTime).change fun _ => firstWord_pair _ _

private theorem divisor : Space (code s) (fun q => q.2.val) :=
  (Space.poly secondWord_polyTime).change fun _ => secondWord_pair _ _

private theorem descend {f : X → X} (h : Space s (s ∘ f)) :
    Space (code s) (code s ∘ child f) :=
  (h.lift Prod.fst (context s)).pair (divisor s)

private theorem evaluateGate (hp : Space s (fun x => [product x]))
    {Y : Type} {u : Y → Word} (x : Y → Query X) {a b : Y → ℕ}
    (ctx : Space u (fun y => code s (x y))) (ha : Short u a) (hb : Short u b) :
    Short u (fun y => gate product (x y) (a y) (b y)) := by
  have test := (hp.lift Prod.fst (context s)).lift x ctx
  have m := (Short.ofWord (divisor s)).lift x ctx
  exact (Short.cond test (ha.mul hb) (ha.add hb)).rem m

variable (hbase : Residues s base) (hl : Space s (s ∘ left)) (hr : Space s (s ∘ right))
    (hp : Space s (fun x => [product x]))
include hbase hl hr hp

theorem residuesWith {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hx : Space u (fun y => s (x y))) (hd : Space u (fun y => ones (depth y)))
    (P : Y → ℕ → X → Prop) (root : ∀ y, P y (depth y) (x y))
    (bl : ∀ y n z, P y (n+1) z → P y n (left z))
    (br : ∀ y n z, P y (n+1) z → P y n (right z))
    {B : ℕ → ℕ} (p : PolynomialBound B)
    (len : ∀ y n z, P y n z → (s z).length ≤ B (u y).length) :
    Residues u (fun y => eval base left right product (depth y) (x y)) := by
  intro Z t f m ctx hm pos
  obtain ⟨w,hw,eq⟩ := hm
  let start (z : Z) : Query X := (x (f z),⟨w z,by rw [eq]; exact pos z⟩)
  have startSpace : Space t (fun z => code s (start z)) := (hx.lift f ctx).pair hw
  have hmod : Short (code s) modulus := Short.ofWord (divisor s)
  have leafSpace : Short (code s) (leaf base) :=
    hbase Prod.fst (context s) hmod (fun q => q.2.property)
  obtain ⟨a,b,bound⟩ := ctx.length
  obtain ⟨c,d,width⟩ := hw.length
  obtain ⟨e,l,poly⟩ := p
  have size := (PolynomialBound.power e l).comp (PolynomialBound.power a b)
  have full := (((PolynomialBound.constant 2).mul size).add
    (PolynomialBound.constant 1)).add (PolynomialBound.power c d)
  let live (z : Z) (n : ℕ) (q : Query X) := P (f z) n q.1 ∧ q.2.val = w z
  have result := Branch.spaceWith (code s) (leaf base) (child left) (child right)
    (gate product) leafSpace (descend s hl) (descend s hr) (evaluateGate s product hp)
    modulus hmod start (fun z => depth (f z)) startSpace (hd.lift f ctx)
    live (fun z => ⟨root (f z),rfl⟩)
    (fun z n q h => ⟨bl _ _ _ h.1,h.2⟩) (fun z n q h => ⟨br _ _ _ h.1,h.2⟩)
    full (by
      intro z n q h
      have le := ((len _ _ _ h.1).trans (poly _)).trans (powerBound_mono e l (bound z))
      rw [code,pairWords_length,h.2]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 1) (width z))
    (by
      intro z n q _
      rw [correct]
      exact (reduced_lt _ q.2.property).le)
  apply result.change
  intro z
  rw [correct]
  change reduced _ (value (w z)) = _
  rw [eq]

theorem residues (bl : ∀ x, (s (left x)).length ≤ (s x).length)
    (br : ∀ x, (s (right x)).length ≤ (s x).length)
    {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hx : Space u (fun y => s (x y))) (hd : Space u (fun y => ones (depth y))) :
    Residues u (fun y => eval base left right product (depth y) (x y)) := by
  obtain ⟨c,k,bound⟩ := hx.length
  exact residuesWith s base left right product hbase hl hr hp x depth hx hd
    (fun y _ z => (s z).length ≤ (s (x y)).length) (fun _ => le_rfl)
    (fun _ _ z h => (bl z).trans h) (fun _ _ z h => (br z).trans h)
    (PolynomialBound.power c k) (fun y _ _ h => h.trans (bound y))

#print axioms residuesWith
#print axioms residues
end Bridge.Workspace.Circuit
