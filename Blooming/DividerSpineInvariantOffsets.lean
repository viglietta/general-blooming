import DividerSpineInvariant

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme.Joints.SameStart
open SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 190000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D μ η δ : ℝ}
    {Z : Scheme I} {S : Scale I r D} {A B : Z.Joints S}

private theorem presc_eq {ι : Type} {x y : Prescriptions ι}
    (a : x.level = y.level) (b : x.source = y.source) : x = y := by
  cases x; cases y; congr

abbrev Slot (Z : Scheme I) (S : Scale I r D) := Σ i, (Z.planar S i).Edge

def incoming (A : Z.Joints S) {i j : Tile I} (w : Z.link i j) (b : Bool) :=
  (Z.planar S j).angle (childEdge Z S w) ((A.pair w).ends b)

def origin (A : Z.Joints S) (i : Tile I) (k : (Z.planar S i).Edge) :
    Option (Slot Z S × Transmission) := A.build.source i k

def data (A : Z.Joints S) : Prescriptions (Slot Z S) := A.build.offsets

def sides (A : Z.Joints S) (μ : ℝ) (i : Tile I) : (Z.planar S i).Edge → Side := A.build.K μ i

theorem origin_eq (A : Z.Joints S) {i j : Tile I} (w : Z.link i j) (b : Bool) :
    origin A j (incoming A w b) = some (⟨i,(Z.planar S i).angle (parentEdge Z S w) b⟩,
      (A.pair w).transmit b) := A.build.source_eq w b

private theorem val_none {ι : Type} (R : Blueprint ι) (μ : ℝ) (i : ι)
    (k : (R.panel i).Edge) (e : R.hinge i k = none) :
    R.value μ i k = R.offsets.shift ⟨i,k⟩ μ := by rw [Blueprint.value,e]

private theorem val_some {ι : Type} (R : Blueprint ι) (μ : ℝ) (i : ι)
    (k : (R.panel i).Edge) (j : ι) (e : R.hinge i k = some j) :
    R.value μ i k = -inset (R.joint j).start (depth μ) (depth μ) := by rw [Blueprint.value,e]

private theorem no_src {ι : Type} (R : Blueprint ι) (i : ι)
    (k : (R.panel i).Edge) (e : ¬∃ j, R.inherits i k j) :
    R.source i k = none := dite_eq_right e

def inherits (A : Z.Joints S) (i : Tile I) (k : (Z.planar S i).Edge) :=
  ∃ j, ∃ w : Z.link j i, ∃ b, incoming A w b = k

private theorem base (A : Z.Joints S) (i : Tile I) (k : (Z.planar S i).Edge)
    (e : ¬ inherits A i k) : origin A i k = none :=
  no_src A.build i k e

def eligible (A : Z.Joints S) (μ η δ : ℝ) : Prop :=
  μ ∈ Set.Ioo (0:ℝ) (1/100) ∧
  (∀ i, (Z.planar S i).polygon.Margin μ) ∧
  100*μ < η ∧
  (∀ k : Slot Z S, width μ * μ / 3 < (data A).shift k μ ∧
    |(data A).shift k μ| ≤ 3*μ^10/μ ∧ tilt ((data A).shift k μ) (depth μ) < δ) ∧
  (∀ k : Slot Z S, ∀ j, depth μ ^ 2 < (data A).shift k μ * inset (A.get j).start (depth μ) (depth μ))

private theorem as_eligible (A : Z.Joints S) :
    A.build.Good μ η δ ↔ eligible A μ η δ :=
  ⟨fun a => ⟨a.small,a.margin,a.far,a.free,a.thin⟩,
   fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩⟩

variable (h : A.SameStart B)
include h

theorem transmit {i j : Tile I} (w : Z.link i j) (b : Bool) :
    (A.pair w).transmit b = (B.pair w).transmit b := by
  let l := parentEdge Z S w
  let r := childEdge Z S w
  let F (u : Bool) (a : ℝ) (p : Initial a) : Transmission :=
    ⟨(Z.planar S i).side l,(Z.planar S i).side ((Z.planar S i).angle l b),
      (Z.planar S j).side r,(Z.planar S j).side ((Z.planar S j).angle r u),
      (Z.planar S i).angle_ne l b,(Z.planar S j).angle_ne r u,a,p⟩
  change F ((A.pair w).ends b) (A.get j).start (A.get j).initial =
    F ((B.pair w).ends b) (B.get j).start (B.get j).initial
  have e (u v : Bool) (a b : ℝ) (ha : Initial a) (hb : Initial b) (e : u = v) (f : a = b) : F u a ha = F v b hb := by subst v b; rfl
  exact e _ _ _ _ _ _ (congrArg (fun x : Equiv.Perm Bool => x b) (h.ends w)) (h j)

theorem source (i : Tile I) (k : (Z.planar S i).Edge) :
    origin A i k = origin B i k := by
  by_cases e : inherits A i k
  · obtain ⟨j,w,b,rfl⟩ := e
    change Z.link j i at w
    have f : incoming A w b = incoming B w b := h.far w b
    rw [origin_eq,f,origin_eq,h.transmit]
  have g : ¬inherits B i k := by
    rintro ⟨j,w,b,rfl⟩
    exact e ⟨j,w,b,h.far w b⟩
  exact (base A i k e).trans (base B i k g).symm

theorem offsets : data A = data B := by
  apply presc_eq
  · funext s
    exact (length A s.1).trans (length B s.1).symm
  · funext s
    exact h.source s.1 s.2

theorem value (μ : ℝ) (i : Tile I) (k : (Z.planar S i).Edge) :
    A.build.value μ i k = B.build.value μ i k := by
  have jj : (fun j => (A.build.joint j).start) = (fun j => (B.build.joint j).start) :=
    funext h
  cases e : A.build.hinge i k with
  | none =>
    have f : B.build.hinge i k = none := e
    have s := congrArg (fun y : Prescriptions (Slot Z S) => y.shift ⟨i,k⟩ μ) h.offsets
    exact (val_none A.build μ i k e).trans (s.trans (val_none B.build μ i k f).symm)
  | some j =>
    have f : B.build.hinge i k = some j := e
    have s := congrArg (fun s => -inset s (depth μ) (depth μ)) (congrFun jj j)
    exact (val_some A.build μ i k j e).trans (s.trans (val_some B.build μ i k j f).symm)

theorem K (μ : ℝ) (i : Tile I) : sides A μ i = sides B μ i := by
  let F := fun v : (Z.planar S i).Edge → ℝ =>
    (Z.planar S i).polygon.namedSide (Z.planar S i).start
      (fun x => v (((Z.planar S i).polygon.labels (Z.planar S i).start).symm x))
  have e : (fun k : (Z.planar S i).Edge => A.build.value μ i k) =
      (fun k => B.build.value μ i k) := funext (fun k => h.value μ i k)
  exact congrArg F e

theorem good (g : A.build.Good μ η δ) : B.build.Good μ η δ := by
  have w (k : Slot Z S) : (data A).shift k μ = (data B).shift k μ :=
    congrArg (fun y : Prescriptions (Slot Z S) => y.shift k μ) h.offsets
  apply (as_eligible B).mpr
  obtain ⟨u,v,z,c,d⟩ := (as_eligible A).mp g
  refine ⟨u,v,z,?_,?_⟩
  · intro k
    let F := fun s => width μ * μ / 3 < s ∧ |s| ≤ 3*μ^10/μ ∧ tilt s (depth μ) < δ
    exact (congrArg F (w k)).mp (c k)
  · intro k j
    let F := fun s j => depth μ ^ 2 < s * inset j (depth μ) (depth μ)
    exact (congrArg₂ F (w k) (h j)).mp (d k j)

#print axioms good
#print axioms K
end FreeNet.Distributed.Twelve.Scheme.Joints.SameStart
