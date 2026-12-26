import SolverShellShiftGauge

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open SaddleKin
open SaddleShell (Point)
set_option maxHeartbeats 90000
set_option synthInstance.maxSize 512

variable {m n : ℕ} {r D : ℝ} {I : SingleCut.Instance n} {Z : Scheme I} {S : Scale I r D}
    {dial : Blade I → ℝ} {P Q : Point} {i : Row I} {j : Col I}

theorem last_gap (rel : Front.Release Z S dial) (e : ∀ l, dial (.inl l) = Front.finish Z S (.inl l))
    (f : Gauge m .left ((Z.board S).row i) (Front.blade Z S (.inl i)) (dial (.inl i)) P)
    (g : Gauge m .right ((Z.board S).col j) (Front.blade Z S (.inr j)) (dial (.inr j)) Q) :
    Reserved m P Q := by
  have a := e i
  have b := rel.span (.inr j)
  simp only [Front.finish,Sum.elim_inl] at a
  simp only [Front.finish,Sum.elim_inr] at b
  have p := f .finish ((Window.finish_iff (Front.soundL Z S i)).mpr a)
  have q := g .release ((Window.release_iff (Front.soundR Z S j)).mpr b)
  unfold Reserved
  apply gap p q
  rintro _ ⟨v,hv,⟨y1,y2⟩,h₁,rfl⟩ _ ⟨u,hu,⟨x1,x2⟩,h₂,rfl⟩ bad
  rw [(Window.finish_iff (Front.soundL Z S i)).mp hv] at bad
  obtain ⟨u',v'⟩ := (Window.release_iff (Front.soundR Z S j)).mp hu
  exact Front.right_release Z S h₁ h₂ u' v' (congrArg point bad)

theorem other_gap {x y : SaddlePolygon.Point} (stage : Front.Stage Z S dial)
    (hx : x ∈ Front.blade Z S (.inl i)) (hy : y ∈ Front.blade Z S (.inr j)) :
    Front.Far r (Front.put Z S dial (.inl i) x) (Front.put Z S dial (.inr j) y) ∨
    (Front.Release Z S dial ∧ ∀ l, dial (.inl l) = Front.finish Z S (.inl l)) := by
  obtain ⟨u,v⟩ := x
  obtain ⟨z,t⟩ := y
  rcases stage with ⟨p,h,rfl⟩|rel
  · exact .inl (Front.chart_clear Z S h hx hy)
  rcases rel.cross with e|e
  · simp only [Front.put,Sum.elim_inl,Sum.elim_inr,e j]
    exact .inl (Front.left_release Z S hx hy (rel.span (.inl i)).1 (rel.span (.inl i)).2)
  exact .inr ⟨rel,e⟩

#print axioms last_gap
#print axioms other_gap
end FreeNet.Distributed.Twelve.ShellScale.Local
