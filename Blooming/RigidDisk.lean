import BasePolygon
namespace FreeNet
noncomputable section
open SaddleKin

theorem full_isometry {d : SaddleKin.V} {b : Spin} (valid : Spin.valid d b)
    (h x y : SaddleKin.V) :
    sq (sub (turnAt d b h x) (turnAt d b h y)) = sq (sub x y) := by
  have diff : sub (turnAt d b h x) (turnAt d b h y) =
      transform d b.1 b.2 (sub x y) := by
    ext <;> simp only [sub,turnAt,transform,add,sm,cross] <;> ring
  have id (w : SaddleKin.V) :
      sq (transform d b.1 b.2 w) = sq w +
        (b.1^2 + sq d*b.2^2 - 2*b.2) * sq (cross d w) := by
    simp only [SaddleKin.sq,dot,transform,add,sm,cross]; ring
  unfold Spin.valid at valid
  rw [diff,id,valid,sub_self,zero_mul,add_zero]

theorem full_inj {d : SaddleKin.V} {b : Spin} (valid : Spin.valid d b)
    (h : SaddleKin.V) : Function.Injective (turnAt d b h) := by
  intro x y eq
  have e := full_isometry valid h x y
  rw [eq] at e
  simp only [SaddleKin.sq, dot, sub, sub_self, zero_mul, add_zero] at e
  ext <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    nlinarith [sq_nonneg (x.x-y.x),sq_nonneg (x.y-y.y),sq_nonneg (x.z-y.z)]

theorem full_pinL (M K I A t : ℝ) (b : Spin) :
    turnAt (leftD K A) b (leftH M K I A 0) (leftH M K I A t) = leftH M K I A t := by
  have eq : cross (leftD K A) (sub (leftH M K I A t) (leftH M K I A 0)) =
      ⟨0,0,0⟩ := by ext <;> simp [leftD,leftH,line,cross,sub] <;> ring
  unfold turnAt transform
  rw [eq]
  ext <;> simp [add,sub,sm,cross]

theorem full_pinR (M K I A t : ℝ) (b : Spin) :
    turnAt (rightD K A) b (rightH M K I A 0) (rightH M K I A t) = rightH M K I A t := by
  have eq : cross (rightD K A) (sub (rightH M K I A t) (rightH M K I A 0)) =
      ⟨0,0,0⟩ := by ext <;> simp [rightD,rightH,line,cross,sub] <;> ring
  unfold turnAt transform
  rw [eq]
  ext <;> simp [add,sub,sm,cross]

variable {E V : Type} [Fintype E] [Fintype V]

def rooted (E V : Type) [Fintype E] [Fintype V] (p : SaddleKin.V) :=
  (p.x,p.y) ∈ root E V ∧ Q (1/(rho E V)^3) ((rho E V)^10) p = 0

def pivot (i : Pin E V) := (side i).centerPt (sc E V) (ix i) 0

theorem placed (b : Angles E V) (i : Pin E V) (y z : ℝ) :
    moved b i y z = turnAt ((rig E V).dir i) (b i) (pivot i) (original i y z) := by
  cases i <;> rfl

theorem fixed (b : Angles E V) (i : Pin E V) (t : ℝ) :
    let H := (side i).centerPt (sc E V) (ix i) t
    turnAt ((rig E V).dir i) (b i) (pivot i) H = H := by
  rcases i with l | k
  · exact full_pinL (1/(rho E V)^3) ((rho E V)^10)
      ((Side.left.mount (sc E V)).I (num l)) ((rig E V).A l) t _
  · exact full_pinR (1/(rho E V)^3) ((rho E V)^10)
      ((Side.right.mount (sc E V)).I (num k)) ((rig E V).B k) t _

theorem root_contact {b : Angles E V} {i : Pin E V} {y z : ℝ}
    (valid : (rig E V).circle b) (ok : rootOK i (moved b i y z))
    (h : rooted E V (moved b i y z)) :
    ∃ t, |t-center (1/rho E V) (1/(rho E V)^40) (ix i)| ≤ 1/2 ∧
      original i y z = (side i).centerPt (sc E V) (ix i) t := by
  rcases ok with pos | out | ⟨t,ht,e⟩
  · exact (pos.ne' h.2).elim
  · have le := (root_exposed i).1 _ h.1
    cases d : side i <;> rw [d] at out le <;> exact (out.not_ge le).elim
  · refine ⟨t, ht, full_inj (valid i) (pivot i) ?_⟩
    rw [fixed,← placed,e]

def strictDisk (G : Network E V) (j₀ : V) : Set (Angles E V) := {b |
  (rig E V).circle b ∧
  (∀ i y z, (y,z) ∈ onLeaf G j₀ i → rooted E V (moved b i y z) →
    ∃ t, |t-center (1/rho E V) (1/(rho E V)^40) (ix i)| ≤ 1/2 ∧
      original i y z = (side i).centerPt (sc E V) (ix i) t) ∧
  (∀ i j y z u w, i ≠ j → (y,z) ∈ onLeaf G j₀ i → (u,w) ∈ onLeaf G j₀ j →
    moved b i y z ≠ moved b j u w)}

theorem strict_between (G : Network E V) (j₀ : V) :
    safeDisk G j₀ ⊆ strictDisk G j₀ ∧ strictDisk G j₀ ⊆ (rig E V).openCores G j₀ := by
  constructor
  · intro b h
    exact ⟨h.1, fun i y z hp => root_contact h.1 (h.2.1 i y z hp),h.2.2⟩
  · intro b h
    exact (rig E V).contains_cores G j₀
      ⟨h.1,fun l k y z u w => h.2.2 (.inl l) (.inr k) y z u w (by simp)⟩

theorem strict_disk_iff (G : Network E V) (j₀ : V) (hs : ∀ j, (G.gate j).simple)
    (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a) :
    JoinedIn (strictDisk G j₀) ((rig E V).angles (G.start a)) (asSpin flat) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) :=
  active_iff G j₀ hs hp ha _ (strict_between G j₀).1 (strict_between G j₀).2

#print axioms FreeNet.strict_disk_iff
end
end FreeNet
