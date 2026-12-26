import StripNominalIncidence

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}

def Hinge (J : SingleCut.Instance m) (i : Tile J) (k : ℕ) (j : Tile J) : Prop :=
  j ≠ Scheme.root J ∧ ((parent J j = i ∧ (sides J j).1 = k) ∨ (j = i ∧ (sides J j).2 = k))

def Free (J : SingleCut.Instance m) (i : Tile J) (k : ℕ) : Prop := ∀ j, ¬ Hinge J i k j

theorem branch {j : Tile J} (h : j ≠ Scheme.root J) :
    Hinge J (parent J j) (sides J j).1 j ∧ Hinge J j (sides J j).2 j :=
  ⟨⟨h,.inl ⟨rfl,rfl⟩⟩,⟨h,.inr ⟨rfl,rfl⟩⟩⟩

theorem index_bound {i j : Tile J} {k : ℕ} (h : Hinge J i k j) : k < sideCount J i := by
  obtain ⟨_,a,b,_⟩ := incidence J j h.1
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a
  exact b

theorem parent_iff {i j : Tile J} : (build J).link i j ↔ j ≠ Scheme.root J ∧ parent J j = i := by
  constructor
  · intro h
    have a := (build J).child_ne h
    exact ⟨a,(build J).link_unique (incidence J j a).1 h⟩
  rintro ⟨a,rfl⟩
  exact (incidence J j a).1

def panel (i : Tile J) := Paired.faceAt (build J) (explicit_scale J) i
def head (i : Tile J) : (panel i).outline.Vertex := Paired.originAt (build J) (explicit_scale J) i

theorem panel_size (i : Tile J) : (panel i).outline.n (head i) + 1 = sideCount J i := by
  rcases i with p|l|k <;> rfl

def encoded (i : Tile J) (k : (panel i).original.Edge) :=
  (build J).tag (explicit_scale J) (Front.finish (build J) (explicit_scale J)) i k

def raw (i : Tile J) (k : (panel i).original.Edge) := Paired.raw (panel i) (head i) k

theorem raw_inj (i : Tile J) : Function.Injective (raw i) := Paired.raw_inj _ _

theorem right_index (i : Tile J) (k : (panel i).original.Edge) :
    ∃ b, raw i ((panel i).original.angle k b) = (raw i k+1) % sideCount J i := by
  rw [←panel_size]
  let A := panel i
  let p := head i
  obtain ⟨t,rfl⟩ := (Paired.index A p).surjective k
  have step : raw i (Paired.index A p (t+1)) = (raw i (Paired.index A p t) + 1) % (A.outline.n p+1) := by
    rw [raw,raw,Paired.index_read,Paired.index_read,Fin.val_add,
      show (1 : A.outline.Index p).val = 1 % (A.outline.n p+1) from rfl,Nat.add_mod_mod]
  suffices ∃ b, A.original.angle (Paired.index A p t) b = Paired.index A p (t+1) by
    obtain ⟨b,e⟩ := this
    exact ⟨b,(congrArg (raw i) e).trans step⟩
  change ∃ b, A.original.angle (A.number (A.outline.labels p t)) b = A.number (A.outline.labels p (t+1))
  rw [A.outline.labels_next]
  rcases A.chart.regular.lt_or_gt with a|a
  · exact ⟨false,(Paired.next_reversed A a _).symm⟩
  exact ⟨true,(Paired.next_forward A a _).symm⟩

theorem entry {i j : Tile J} {k : ℕ} (h : Hinge J i k j) :
    ∃ e : (panel i).original.Edge, raw i e = k ∧ encoded i e = some j ∧
      ∀ b, encoded i ((panel i).original.angle e b) = none := by
  have u := (incidence J j h.1).1
  have eq := Paired.codes_eq (build J) (explicit_scale J) u
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,(congrArg Prod.fst eq).symm,Scheme.Joints.parentTag _ _ u⟩
  exact ⟨_,(congrArg Prod.snd eq).symm,Scheme.Joints.childTag _ _ u⟩

theorem unique {i j l : Tile J} {k : ℕ} (h : Hinge J i k j) (g : Hinge J i k l) : j = l := by
  obtain ⟨e,rfl,a,_⟩ := entry h
  obtain ⟨d,f,b,_⟩ := entry g
  obtain rfl := raw_inj i f
  exact Option.some.inj (a.symm.trans b)

theorem separate {i j : Tile J} {k : ℕ} (h : Hinge J i k j) :
    Free J i ((k+1)%sideCount J i) := by
  obtain ⟨e,rfl,_,a⟩ := entry h
  obtain ⟨b,u⟩ := right_index i e
  intro l g
  obtain ⟨d,p,m,_⟩ := entry g
  obtain rfl := raw_inj i (p.trans u.symm)
  cases (m.symm.trans (a b))

theorem bridge (J : SingleCut.Instance m) : Free J (Scheme.root J) 0 := by
  intro j h
  obtain ⟨e,a,b,_⟩ := entry h
  let z := build J
  let t := explicit_scale J
  have d : raw (Scheme.root J) (z.spare t) = 0 := by
    change Paired.raw (z.baseSheet t none) (z.spare_corners t).choose
      ((z.baseSheet t none).number (z.spare_corners t).choose) = 0
    rw [Paired.raw_number,SaddlePolygon.Boundary.Outline.ordinal_base]
  obtain rfl := raw_inj (Scheme.root J) (a.trans d.symm)
  cases (b.symm.trans (z.bridge_tag (Front.stop_stage z t)))

#print axioms unique
#print axioms separate
#print axioms bridge
end PairedInteger.Strip.Topology
end
