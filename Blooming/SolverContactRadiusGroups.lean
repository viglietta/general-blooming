import SolverContactRadiusAnchor
import SolverContactRadiusWeak

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
open Layout (project)
noncomputable section

variable {m n k : ℕ} {P : Term} {a r ε : ℝ} {le : m ≤ n}
    {x y : Vec n} {z w : Packet n k}

theorem group_joined (hw : w ∈ group n k P z) :
    JoinedIn (locus n P) (base n k z) (base n k w) := by
  have p : JoinedIn (state n k P) z w := hw
  apply (p.map (base_cont n k).continuousOn).mono
  rintro _ ⟨v,hv,rfl⟩
  exact (base_mem hv).1

theorem raise_joined (sign : ε^2 = 1) (hx : x ∈ inner n P (size k))
    (h : up y (size k) ∈ connectedComponentIn (level n P (size k)) (up x (size k))) :
    JoinedIn (state n k P) (raise n k ε x) (raise n k ε y) := by
  let f := encode n k ∘ turn ε
  have cf : Continuous f := (encode_cont n k).comp (turn_cont n ε)
  have mem : up x (size k) ∈ level n P (size k) := up_mem hx.1 hx.2
  have conn : IsPreconnected (connectedComponentIn (level n P (size k)) (up x (size k))) :=
    isPreconnected_connectedComponentIn
  have sub : f '' connectedComponentIn (level n P (size k)) (up x (size k)) ⊆ state n k P := by
    rintro _ ⟨p,hp,rfl⟩
    exact encode_mem (turn_mem sign (connectedComponentIn_subset _ _ hp))
  have src := mem_image_of_mem f (mem_connectedComponentIn mem)
  have dst := mem_image_of_mem f h
  have hit := (conn.image f cf.continuousOn).subset_connectedComponentIn src sub dst
  rw [connectedComponentIn_eq_image (sub src)] at hit
  obtain ⟨v,hv,e⟩ := hit
  change JoinedIn (state n k P) (f (up x (size k))) (f (up y (size k)))
  rw [← e]
  exact (zero_join (SectionTerms.degree _ _) ⟨_,sub src⟩ v).mp hv

theorem group_full (hz : z ∈ state n k P) (low : NoMin n P r)
    (good : Safe (n+1) (extra n P) r) (lt : r < size k)
    (hx : x ∈ cut (part n P (base n k z)) (penalty 0) r) :
    ∃ v ∈ group n k P z, base n k v = x := by
  obtain ⟨w,hw,bd⟩ := group_minimum hz low
  have ws : w ∈ state n k P := pathComponentIn_subset hw
  obtain ⟨ε,sign,e⟩ := raise_base ws
  have inW : base n k w ∈ inner n P r := ⟨(base_mem ws).1,bd⟩
  have inX : x ∈ inner n P r := ⟨pathComponentIn_subset hx.1,hx.2⟩
  have p : JoinedIn (locus n P) (base n k w) x := (group_joined hw).symm.trans hx.1
  have conn := (truncate good inW inX lt).mp p
  have lifted := raise_joined sign (base_mem ws) conn
  rw [e] at lifted
  exact ⟨_,(show JoinedIn (state n k P) z w from hw).trans lifted,base_raise _⟩

def outer (k : ℕ) := thrice k + 1

def close (le : m ≤ n) (k : ℕ) (z w : Packet n (outer k)) :=
  penalty 0 (base n (outer k) z) ≤ size k ∧
  penalty 0 (base n (outer k) w) ≤ size (thrice k) ∧
  score (project le) (project le) (base n (outer k) z,base n (outer k) w)
    ≤ (size (twice k))⁻¹

def edge (le : m ≤ n) (P : Term) (k : ℕ) (z w : Packet n (outer k)) :=
  ∃ u ∈ group n (outer k) P z, ∃ v ∈ group n (outer k) P w, close le k u v

def shadow (le : m ≤ n) (P : Term) (k : ℕ) (z : Packet n (outer k)) :=
  project le '' part n P (base n (outer k) z)

theorem Rounded.edge_iff (h : Rounded le P k) {z w : Packet n (outer k)}
    (hz : z ∈ state n (outer k) P) (hw : w ∈ state n (outer k) P) :
    (∃ u ∈ shadow le P k z, u ∈ closure (shadow le P k w)) ↔ edge le P k z w := by
  refine (h.weak_iff (base_mem hz).1 (base_mem hw).1).trans ?_
  constructor
  · rintro ⟨x,hx,y,hy,d⟩
    have bx : x ∈ cut (part n P (base n (outer k) z)) (penalty 0) (size (thrice k)) :=
      ⟨hx.1,show penalty 0 x ≤ size (thrice k) from le_trans hx.2 h.plan.hr⟩
    obtain ⟨u,hu,eu⟩ := group_full hz h.plan.base h.plan.safe (size_step _) bx
    obtain ⟨v,hv,ev⟩ := group_full hw h.plan.base h.plan.safe (size_step _) hy
    refine ⟨u,hu,v,hv,?_⟩
    rw [close,eu,ev]
    exact ⟨hx.2,hy.2,d⟩
  · rintro ⟨u,hu,v,hv,s,t,d⟩
    exact ⟨_,⟨group_joined hu,s⟩,_,⟨group_joined hv,t⟩,d⟩

theorem Rounded.incident_iff (h : Rounded le P k) {z w : Packet n (outer k)}
    (hz : z ∈ state n (outer k) P) (hw : w ∈ state n (outer k) P) :
    Signs.incident (shadow le P k z) (shadow le P k w) ↔ edge le P k w z ∨ edge le P k z w :=
  or_congr (h.edge_iff hw hz) (h.edge_iff hz hw)

theorem Rounded.cover (h : Rounded le P k) (hx : x ∈ locus n P) :
    ∃ z ∈ state n (outer k) P, shadow le P k z = project le '' part n P x := by
  obtain ⟨u,hu,same⟩ := anchor h.plan.base hx
  have ini : u ∈ inner n P (size (outer k)) :=
    ⟨hu.1,show penalty 0 u ≤ size (outer k) from le_trans hu.2 (size_step _).le⟩
  exact ⟨_,raise_mem (ε:=1) (by norm_num) ini,by rw [shadow,base_raise,same]⟩

#print axioms Rounded.incident_iff
#print axioms Rounded.cover
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell
