import ExtractTrace

noncomputable section
namespace SmallLock
open SaddleShell Extraction

variable {α : Type} {D : FiniteDrawing.Data α} {f g : α} {N : Flattening D}
    {rule : ContactPolicy}

theorem Flattening.scaled_plane (N : Flattening D) {a : ℝ} (ha : a ≠ 0) :
    ∃ X Y : Point, X ≠ Y ∧ ∀ f, ∀ w ∈ D f,
      sqDist (trace N a f w.1 4) X = sqDist (trace N a f w.1 4) Y := by
  obtain ⟨X,Y,hne,hp⟩ := N.terminal
  refine ⟨a • X,a • Y,?_,?_⟩
  · intro he
    apply hne
    simpa only [inv_smul_smul₀ ha] using congrArg (a⁻¹ • ·) he
  intro f w hw
  unfold trace
  rw [scale_sqDist,scale_sqDist,hp _ ⟨f,w,hw,rfl⟩]

theorem Flattening.Collision.flip (h : N.Collision f g) : N.Collision g f := by
  obtain ⟨t,ht,p,q,hp,hq,he⟩ := h
  exact ⟨t,ht,q,p,hq,hp,he.symm⟩

def Flattening.ofMotion (M : FiniteDrawing.Motion D rule)
    (flat : ∀ f, ∀ w ∈ D f, w.2.2.2 = 0) : Flattening D where
  send := M.send
  continuous := M.continuous
  start := M.start
  rigid := M.rigid
  retains f g w hf hg := by
    have mem (i : α) (h : w ∈ D i) : w.1 ∈ FiniteDrawing.polygon D i :=
      subset_convexHull ℝ _ ⟨w,h,rfl⟩
    exact M.retains f g _ (mem _ hf) (mem _ hg)
      ((M.finish f w hf).trans (M.finish g w hg).symm)
  terminal := by
    refine ⟨(0,0,1),(0,0,-1),by norm_num,?_⟩
    rintro _ ⟨f,w,hw,rfl⟩
    rw [M.finish f w hw]
    simp only [sqDist,flat f w hw]
    ring

theorem Flattening.no_collision (M : FiniteDrawing.Motion D rule)
    (flat : ∀ f, ∀ w ∈ D f, w.2.2.2 = 0) (hne : f ≠ g) :
    ¬ (ofMotion M flat).Collision f g := by
  rintro ⟨t,ht,p,q,hp,hq,he⟩
  have legal := M.safe f g p hp.mem q hq.mem t ht he
  cases rule with
  | original =>
    change p = q at legal
    exact hne (hq.alone f (legal ▸ hp.mem))
  | openFaces => exact hne (legal hp.alone hq.alone)

end SmallLock
