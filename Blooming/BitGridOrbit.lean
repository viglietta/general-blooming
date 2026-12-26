import BitGridSlopes

namespace FreeNet.BitGrid
open SaddleKin
noncomputable section

def Vec (b : ℕ) (p : SaddleKin.V) := Height b p.x ∧ Height b p.y ∧ Height b p.z

variable {E F : Type} [Fintype E] [Fintype F]
variable {m n : ℕ} {p q : SaddleKin.V}

theorem Vec.mono (v : Vec m p) (e : m ≤ n) : Vec n p :=
  ⟨v.1.mono e,v.2.1.mono e,v.2.2.mono e⟩
theorem Vec.add (v : Vec m p) (u : Vec n q) : Vec (m+n+1) (SaddleKin.add p q) :=
  ⟨v.1.add u.1,v.2.1.add u.2.1,v.2.2.add u.2.2⟩
theorem Vec.sub (v : Vec m p) (u : Vec n q) : Vec (m+n+1) (SaddleKin.sub p q) :=
  ⟨v.1.sub u.1,v.2.1.sub u.2.1,v.2.2.sub u.2.2⟩
theorem Vec.sm {x : ℝ} (v : Vec m p) (h : Height n x) : Vec (n+m) (SaddleKin.sm x p) :=
  ⟨h.mul v.1,h.mul v.2.1,h.mul v.2.2⟩
theorem Vec.cross (v : Vec m p) (u : Vec n q) :
    Vec (m+n+(m+n)+1) (SaddleKin.cross p q) :=
  ⟨(v.2.1.mul u.2.2).sub (v.2.2.mul u.2.1),
    (v.2.2.mul u.1).sub (v.1.mul u.2.2),(v.1.mul u.2.1).sub (v.2.1.mul u.1)⟩
theorem Vec.sq (v : Vec m p) : Height (6*m+2) (SaddleKin.sq p) :=
  (((v.1.mul v.1).add (v.2.1.mul v.2.1)).add (v.2.2.mul v.2.2)).mono (by omega)

theorem Vec.spin {q x : ℝ} (v : Vec m p) (h : Height n (q*x)) :
    Height (6*m+4*n+4) (Spin.dial p q x).1 ∧ Height (6*m+4*n+4) (Spin.dial p q x).2 := by
  have den := Height.one.add (v.sq.mul (h.pow 2))
  exact ⟨((Height.two.mul h).div den).mono (by omega),
    ((Height.two.mul (h.pow 2)).div den).mono (by omega)⟩

def anchor : Pin E F → SaddleKin.V
  | .inl l => (rig E F).pinL l
  | .inr k => (rig E F).pinR k

abbrev cost (E F : Type) [Fintype E] [Fintype F] := maxCost (count E F)

theorem direction (i : Pin E F) : Vec (11*cost E F+1) ((rig E F).dir i) := by
  have r := scalar (E:=E) (F:=F)
  have a := (data i).2
  have z := (r.pow 10).mul (Height.one.sub a)
  rcases i with l|k
  · exact ⟨a.neg.mono (by unfold cost; omega),Height.one.neg.mono (Nat.zero_le _),
      z.mono (by unfold cost; omega)⟩
  · exact ⟨Height.one.mono (Nat.zero_le _),a.mono (by unfold cost; omega),
      z.mono (by unfold cost; omega)⟩

theorem base_point (i : Pin E F) : Vec (15*cost E F+3) (anchor i) := by
  have r := scalar (E:=E) (F:=F)
  have a := (data i).2
  have p := (data i).1.add (a.mul Height.zero)
  have m := Height.one.div (r.pow 3)
  rcases i with l|k
  · have z := m.add ((r.pow 10).mul (p.sub Height.zero))
    exact ⟨p.mono (by unfold cost; omega),Height.zero.mono (Nat.zero_le _),
      z.mono (by unfold cost; omega)⟩
  · have z := m.add ((r.pow 10).mul (Height.zero.sub p))
    exact ⟨Height.zero.mono (Nat.zero_le _),p.mono (by unfold cost; omega),
      z.mono (by unfold cost; omega)⟩

omit [Fintype E] [Fintype F] in
theorem start_bit (G : Network E F) (a : E → Bool) (i : Pin E F) :
    Height 1 (signal (G.start a) i) := by
  classical
  have z := Height.zero.mono (show 0 ≤ 1 by decide)
  rcases i with l|k
  · cases l <;> simp only [signal,readL,Network.start,Network.posed,enc]
    all_goals try split
    all_goals first | exact z | exact Height.two | exact Height.two.neg
  · cases k <;> simp only [signal,readR,Network.start,Network.posed,Network.selectors]
    case b j =>
      cases G.gate j <;> simp only [Gate.park] <;> (try split_ifs) <;>
        first | exact z | exact Height.two | exact Height.two.neg
    all_goals exact z

def orbitCost (t : ℕ) := 174*maxCost t + 18

theorem pose (G : Network E F) (a : E → Bool) (i : Pin E F) :
    Height (orbitCost (count E F)) ((rig E F).angles (G.start a) i).1 ∧
    Height (orbitCost (count E F)) ((rig E F).angles (G.start a) i).2 := by
  have r := scalar (E:=E) (F:=F)
  have k : Height (maxCost (count E F)*27+1+1) ((rig E F).q * signal (G.start a) i) :=
    ((r.pow 27).div Height.two).mul (start_bit G a i)
  have v := (direction i).spin k
  exact ⟨v.1.mono (by unfold cost orbitCost; omega),v.2.mono (by unfold cost orbitCost; omega)⟩

inductive Field | slope | offset | dx | dy | dz | hx | hy | hz | u | b
  deriving DecidableEq, Fintype

def orbit (G : Network E F) (a : E → Bool) (p : Pin E F × Field) :=
  let i := p.1
  let d := (rig E F).dir i
  let h := anchor i
  let b := (rig E F).angles (G.start a) i
  match p.2 with
  | .slope => slopeAt i
  | .offset => interceptAt i
  | .dx => d.x
  | .dy => d.y
  | .dz => d.z
  | .hx => h.x
  | .hy => h.y
  | .hz => h.z
  | .u => b.1
  | .b => b.2

theorem orbit_height (G : Network E F) (a : E → Bool) (p : Pin E F × Field) :
    Height (orbitCost (count E F)) (orbit G a p) := by
  obtain ⟨i,f⟩ := p
  have d := (direction i).mono (show 11*cost E F+1 ≤ orbitCost (count E F) by
    unfold cost orbitCost; omega)
  have h := (base_point i).mono (show 15*cost E F+3 ≤ orbitCost (count E F) by
    unfold cost orbitCost; omega)
  have small : maxCost (count E F) ≤ orbitCost (count E F) := by unfold orbitCost; omega
  cases f
  · exact (data i).2.mono small
  · exact (data i).1.mono small
  · exact d.1
  · exact d.2.1
  · exact d.2.2
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · exact (pose G a i).1
  · exact (pose G a i).2

theorem orbit_grid (G : Network E F) (a : E → Bool) :
    Grid (orbit G a) (count E F * 10 * orbitCost (count E F)) := by
  have c : Fintype.card Field = 10 := by decide
  simpa only [Fintype.card_prod,c,pin_count] using common (orbit_height G a)

end
end FreeNet.BitGrid

#print axioms FreeNet.BitGrid.orbit_grid
