import BitGridLeaves

namespace FreeNet.BitGrid
open SaddlePolygon SaddleMount

def embedCost (b n : ℕ) := 100*b+2*n+20
def moveCost (b n : ℕ) := 2000*b+20*n+500

variable {E F : Type} [Fintype E] [Fintype F] {n : ℕ} {y z : ℝ}

theorem original_height (i : Pin E F) (hy : Height n y) (hz : Height n z) :
    Vec (embedCost (cost E F) n) (original i y z) := by
  have hr : Height (cost E F) (rig E F).r := scalar
  have basic : n ≤ embedCost (cost E F) n := by unfold embedCost; omega
  rcases i with l|k
  · have hi := row_height (F:=F) l
    have ha := coeffL (F:=F) l
    have t := (Height.two.mul (hr.pow 20)).mul hi
    have m := t.mul (hr.pow 10)
    have c := ((Height.one.sub m).mul ha).add m
    have u := (hi.add (c.mul hy)).add (t.mul hz)
    exact ⟨u.mono (by unfold embedCost; omega),hy.mono basic,hz.mono basic⟩
  · have hi := col_height (E:=E) k
    have ha := coeffR (E:=E) k
    have t := (Height.two.mul (hr.pow 20)).mul hi
    have m := t.mul (hr.pow 10)
    have c := ((Height.one.sub m).mul ha).add m
    have u := (hi.add (c.mul hy)).sub (t.mul hz)
    exact ⟨hy.mono basic,u.mono (by unfold embedCost; omega),hz.mono basic⟩

theorem move_bound {d h p : SaddleKin.V} {x : Spin} {t : ℕ}
    (hd : Vec (11*maxCost t+1) d) (hh : Vec (15*maxCost t+3) h)
    (hp : Vec (embedCost (maxCost t) n) p)
    (hx : Height (orbitCost t) x.1 ∧ Height (orbitCost t) x.2) :
    Vec (moveCost (maxCost t) n) (turnAt d x h p) := by
  have v := hp.sub hh
  have a := hd.cross v
  have r := hh.add (v.add ((a.sm hx.1).add ((hd.cross a).sm hx.2)))
  exact r.mono (by unfold moveCost orbitCost embedCost; omega)

theorem moved_height (G : Network E F) (a : E → Bool) (i : Pin E F)
    (hy : Height n y) (hz : Height n z) :
    Vec (moveCost (cost E F) n) (moved ((rig E F).angles (G.start a)) i y z) := by
  have m := move_bound (direction i) (base_point i) (original_height i hy hz)
    (pose G a i)
  cases i <;> exact m

theorem leaf_output (G : Network E F) (j₀ : F) (i : Pin E F) :
    let b := cost E F
    let n := ptCost b
    ∃ g : LeafSlots i → Point, onLeaf G j₀ i = convexHull ℝ (Set.range g) ∧
      ∀ j, PointBound n (g j) ∧ Vec (embedCost b n) (original i (g j).1 (g j).2) ∧
        ∀ a : E → Bool, Vec (moveCost b n)
          (moved ((rig E F).angles (G.start a)) i (g j).1 (g j).2) := by
  obtain ⟨g,eq,h⟩ := leaf_height G j₀ i
  exact ⟨g,eq,fun j => ⟨h j,original_height i (h j).1 (h j).2,
    fun a => moved_height G a i (h j).1 (h j).2⟩⟩

end FreeNet.BitGrid

#print axioms FreeNet.BitGrid.leaf_output
