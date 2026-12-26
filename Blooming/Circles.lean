import Turns

namespace FreeNet.Layout
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V] (d : Layout E V)
    (G : Network E V) (j₀ : V)

def working (b : Angles E V) := d.front b ∧ ClosedBox (d.decodeA b)
def inner (b : Angles E V) := d.frontOpen b ∧ Interior (d.decodeA b)

omit [Fintype E] [Fintype V] in
theorem closed_working : IsClosed {b | d.working b} := by
  have h : IsClosed {b | d.front b} := by
    simp only [front, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  exact h.inter (box_closed d.decode_cont)

theorem open_inner : IsOpen {b | d.inner b} := by
  have h : IsOpen {b | d.frontOpen b} := by
    simp only [frontOpen, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  exact h.inter (inside_open d.decode_cont)

theorem outside {a : E → Bool} (ha : G.legal a) (hs : ∀ j, (G.gate j).simple)
    {b : Angles E V} (out : ¬ d.inner b)
    (path : JoinedIn (d.openCores G j₀) (d.angles (G.start a)) b) :
    Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  obtain ⟨p,hp⟩ := path
  have h := (G.start_in _ ha).closed
  have init := d.signal_cancel (a := G.start a)
    (fun i => (signal_all h.1 h.2.1 h.2.2 i).trans (by norm_num))
  refine G.escape (j₀ := j₀) (s := 0) (t := 1) (d.decode_cont.comp p.continuous)
    (d.closed_working.preimage p.continuous) (d.open_inner.preimage p.continuous)
    ?_ (fun _ hr => hr.2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    exact ⟨fun i => (ht.1 i).le, ht.2.closed⟩
  · intro t ht hne hint
    exact hne ⟨d.front_boundary (hp t).1 ht.1 ht.2,hint⟩
  · intro t ht
    apply (d.valid G j₀).weak hs _ _ ht.2
    apply (d.angle_test G j₀ _).mp
    rw [d.chart_cancel (hp t).1 ht.1]
    exact hp t
  · change d.working (p 0)
    rw [p.source]
    exact ⟨init.1,by rw [init.2]; exact h⟩
  · rw [Function.comp_apply,p.source,init.2]
    exact enc_done a
  · change ¬d.inner (p 1)
    rw [p.target]
    exact out

theorem unrestricted_cores (hs : ∀ j, (G.gate j).simple)
    (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a) :
    JoinedIn (d.openCores G j₀) (d.angles (G.start a)) (d.angles Network.released) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · apply d.outside G j₀ ha hs
    have small : ∀ i, |signal (Network.released (E := E) (V := V)) i| ≤ 5 :=
      signal_all (by intro; norm_num [Network.released]) (by intro; norm_num [Network.released])
        (by intro; norm_num [Network.released])
    intro hi
    have k := hi.2.2.2 Aux.g
    rw [(d.signal_cancel small).2] at k
    norm_num [Network.released] at k
  · intro run
    have D := d.valid G j₀
    have fromCore := G.enough j₀ hp ha run
    apply (fromCore.map d.angles_cont.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact (d.angle_test G j₀ z).mpr (D.outer (D.strong hs hz))

end
end FreeNet.Layout

namespace FreeNet

theorem full_circles {E V : Type} [Fintype E] [Fintype V] (G : Network E V)
    (j₀ : V) (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    {a : E → Bool} (ha : G.legal a) :
    let d := paper E V
    JoinedIn (d.openCores G j₀) (d.angles (G.start a)) (d.angles Network.released) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) :=
  (paper E V).unrestricted_cores G j₀ hs hp ha

#print axioms FreeNet.full_circles
#print axioms FreeNet.mounted_cores
end FreeNet
