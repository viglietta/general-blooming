import DividerMotionWindow

noncomputable section
namespace SaddleShell.DividerMotion
open Set
open scoped Classical
variable {ι : Type} {i j k : ι} {R : Blueprint ι} {η : ℝ}

namespace Original
variable (A : Original)

theorem count_ge : 2 ≤ A.polygon.n A.start := by
  obtain ⟨μ,hμ,hm⟩ := A.polygon.tolerance
  exact LeafRef.min_count (A.polygon.namedCorners A.start (hm μ ⟨hμ,le_rfl⟩) 0)

theorem neighbor (e : A.Edge) (b : Bool) :
    A.corner e b ∈ A.foot (A.angle e b) := by
  have h : A.corner e b = A.corner (A.angle e b) (!b) := by
    cases b <;> simp [corner,angle]
  rw [h]
  exact A.corner_mem _ _

theorem on_front (e : A.Edge) : A.foot e ⊆ A.front := by
  rintro _ ⟨z,hz,_,rfl⟩
  exact ⟨_,hz,rfl⟩
end Original

namespace Blueprint
variable (R)

def up (i : ι) (h : i ≠ R.hub) := (R.parent i h).choose
theorem uplink (i : ι) (h : i ≠ R.hub) : R.edge (R.up i h) i := (R.parent i h).choose_spec

def base (i : ι) : (R.panel i).Edge :=
  if h : i = R.hub then h.symm ▸ R.spare else (R.pair _ _ (R.uplink i h)).j

theorem base_root : R.base R.hub = R.spare := by simp [base]

theorem incoming (h : R.edge i j) : R.base j = (R.pair i j h).j := by
  have a := R.no_hub h
  rw [base,dite_eq_right a]
  have e := R.unique _ _ _ h (R.uplink j a)
  subst i
  rfl

def rev (i : ι) : Bool :=
  if h : i = R.hub then false
  else (R.pair _ _ (R.uplink i h)).ends (!(rev (R.up i h)))
termination_by R.rank i
decreasing_by rw [R.rank_edge (R.uplink i h)]; omega

theorem child_rev (h : R.edge i j) :
    R.rev j = (R.pair i j h).ends (!(R.rev i)) := by
  have a := R.no_hub h
  rw [rev,dite_eq_right a]
  have e := R.unique _ _ _ h (R.uplink j a)
  subst i
  rfl

def number (i : ι) : Equiv.Perm (R.panel i).Edge where
  toFun z := if R.rev i then R.base i-z else z-R.base i
  invFun z := if R.rev i then R.base i-z else z+R.base i
  left_inv x := by cases h : R.rev i <;> simp
  right_inv x := by cases h : R.rev i <;> simp

theorem initial (i : ι) : R.number i (R.base i) = 0 := by
  simp [number]

theorem is_zero (i : ι) (e : (R.panel i).Edge) : R.number i e = 0 ↔ e = R.base i :=
  by rw [← R.initial i,(R.number i).injective.eq_iff]

theorem next (i : ι) (e : (R.panel i).Edge) :
    R.number i ((R.panel i).angle e (!(R.rev i))) = R.number i e+1 := by
  cases h : R.rev i <;> simp [number,h,Original.angle] <;> abel

theorem previous (i : ι) (e : (R.panel i).Edge) :
    R.number i ((R.panel i).angle e (R.rev i)) = R.number i e-1 := by
  cases h : R.rev i <;> simp [number,h,Original.angle] <;> abel

theorem start_ne (e : R.edge i j) : (R.pair i j e).i ≠ R.base i := by
  intro he
  have h := R.pHinge i j e
  rw [he] at h
  by_cases hi : i = R.hub
  · subst i
    rw [R.base_root,R.bridge] at h
    contradiction
  obtain ⟨k,hk⟩ := R.parent i hi
  rw [R.incoming hk,R.cHinge] at h
  exact R.ne_edge e (Option.some.inj h)

theorem away (hη : 0 < η) (h0 : R.Safe η 0) (e : R.edge i j) (b : Bool) :
    (R.panel i).angle (R.pair i j e).i b ≠ R.base i := by
  intro he
  by_cases hi : i = R.hub
  · subst i
    rw [R.base_root] at he
    let M := R.pair R.hub j e
    have a := (R.panel R.hub).neighbor M.i b
    rw [show (R.panel R.hub).angle M.i b = R.spare from he] at a
    have c := (R.panel j).on_front M.j ((R.panel j).corner_mem M.j (M.ends b))
    rw [← M.matching b] at c
    have h := h0.foot j (R.no_hub e) _ a _ c
    simp only [run_zero,sqDist,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    exact (sq_pos_of_pos hη).not_ge h
  obtain ⟨k,hk⟩ := R.parent i hi
  have a := R.pFree i j e b
  unfold Original.Pair.near at a
  rw [he,R.incoming hk,R.cHinge] at a
  contradiction

theorem separated (e : R.edge i j) (f : R.edge i k) :
    R.number i (R.pair i k f).i ≠ R.number i (R.pair i j e).i + 1 := by
  rw [← R.next]
  intro h
  have a := R.pHinge i k f
  rw [(R.number i).injective h] at a
  have h' : (none : Option ι) = some k := (R.pFree _ _ e _).symm.trans a
  contradiction

theorem inner (hη : 0 < η) (h0 : R.Safe η 0) (e : R.edge i j) :
    Inner (R.number i (R.pair i j e).i) := by
  let a := (R.pair i j e).i
  let x := R.number i a
  have nz : x ≠ 0 := (R.is_zero i a).not.mpr (R.start_ne e)
  have ha : x-1 ≠ 0 := by
    change R.number i a-1 ≠ 0
    rw [← R.previous]
    exact (R.is_zero i _).not.mpr (R.away hη h0 e _)
  have hb : x+1 ≠ 0 := by
    change R.number i a+1 ≠ 0
    rw [← R.next]
    exact (R.is_zero i _).not.mpr (R.away hη h0 e _)
  have hn : x.val ≠ 0 := fun h => nz (Fin.ext h)
  have h1 : x.val ≠ 1 := by
    intro h
    have eq := (LeafRef.next_iff nz (j := 0)).mpr (by simp [h])
    exact ha (eq_sub_iff_add_eq.mpr eq.symm |>.symm)
  have hu := (LeafRef.next_iff hb (j := x)).mp rfl
  have hx := (x+1).isLt
  change Inner x
  exact ⟨by omega,by omega⟩

#print axioms inner
#print axioms separated
end Blueprint
end SaddleShell.DividerMotion
