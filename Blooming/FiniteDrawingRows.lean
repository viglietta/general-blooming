import FiniteDrawingPush

noncomputable section
namespace FiniteDrawing
open SaddleShell
open scoped Classical
variable {ι : Type} {H : Ports ι} {μ : ℝ} {F : Family H μ} {C : Cuts F}
    {A : Axes F} (W : Docking A C) {m : Option ι}

def basePoints (F : Family H μ) (m : Option ι) (p : ℝ) : Finset Point :=
  let M := F.panel m
  Finset.univ.image (fun j => M.mark j 0 p) ∪ Finset.univ.image (fun j => M.mark j 1 p)

theorem base_set (p : ℝ) :
    (↑(basePoints F m p) : Set Point) = (F.panel m).baseCorners p := by
  simp [basePoints,Model.baseCorners]

theorem base_cost (p : ℝ) :
    (basePoints F m p).card ≤ 2*((F.panel m).n + 1) := by
  unfold basePoints
  refine (Finset.card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add
    (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))

def tips (d : Cuts.Id F) : Finset Point :=
  match d with
  | ⟨k,.front⟩ => basePoints F k 0
  | ⟨k,.rear⟩ => basePoints F k 1
  | ⟨k,.side j _⟩ =>
    let M := F.panel k
    {M.mark j 0 0,M.mark j 0 1,M.mark j 1 0,M.mark j 1 1}

theorem tip_hull (C : Cuts F) (d : Cuts.Id F) :
    convexHull ℝ (↑(tips d) : Set Point) = C.polygon d := by
  rcases d with ⟨k,l⟩
  cases l with
  | front =>
    simpa [tips,base_set,Cuts.baseId] using
      (C.base_hull (m:=k) (p:=0) (.inl rfl)).symm
  | rear =>
    simpa [tips,base_set,Cuts.baseId] using
      (C.base_hull (m:=k) (p:=1) (.inr rfl)).symm
  | side j h => simpa [tips] using (C.strip_hull j h).symm

theorem tip_in (C : Cuts F) {d : Cuts.Id F} {P : Point} (h : P ∈ tips d) :
    P ∈ C.polygon d := by
  rw [← tip_hull]
  exact subset_convexHull ℝ _ h

theorem tip_coords {d : Cuts.Id F} {P : Point} (h : P ∈ tips d) :
    ∃ j u p, (u = (0:ℝ) ∨ u = 1) ∧ (p = (0:ℝ) ∨ p = 1) ∧ (F.panel d.1).mark j u p = P := by
  rcases d with ⟨k,l⟩
  cases l with
  | front =>
    simp only [tips,basePoints,Finset.mem_union,Finset.mem_image] at h
    rcases h with ⟨j,_,rfl⟩|⟨j,_,rfl⟩
    · exact ⟨j,0,0,.inl rfl,.inl rfl,rfl⟩
    · exact ⟨j,1,0,.inr rfl,.inl rfl,rfl⟩
  | rear =>
    simp only [tips,basePoints,Finset.mem_union,Finset.mem_image] at h
    rcases h with ⟨j,_,rfl⟩|⟨j,_,rfl⟩
    · exact ⟨j,0,1,.inl rfl,.inr rfl,rfl⟩
    · exact ⟨j,1,1,.inr rfl,.inr rfl,rfl⟩
  | side j hj =>
    simp only [tips,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨j,0,0,.inl rfl,.inl rfl,rfl⟩
    · exact ⟨j,0,1,.inl rfl,.inr rfl,rfl⟩
    · exact ⟨j,1,0,.inr rfl,.inl rfl,rfl⟩
    · exact ⟨j,1,1,.inr rfl,.inr rfl,rfl⟩

def rows : Data (Cuts.Id F) := fun d => (tips d).image fun P => (P,target W d P)

theorem rows_valid : Presents W (rows W) where
  shape d := by
    rw [polygon,← tip_hull]
    congr 1
    ext P
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨Q,hq,rfl⟩ := Finset.mem_image.mp hv
      exact hq
    · exact fun hp => ⟨_,Finset.mem_image.mpr ⟨P,hp,rfl⟩,rfl⟩
  sample := by
    intro d v h
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp h
    rfl

theorem rows_corner (d : Cuts.Id F) {v} (hv : v ∈ rows W d) : IsCorner (C.polygon d) v.1 := by
  obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨j,u,p,hu,hp',rfl⟩ := tip_coords hp
  exact C.corner_of_mark d j hu hp' (tip_in C hp)

end FiniteDrawing
