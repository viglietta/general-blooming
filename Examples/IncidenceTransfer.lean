import IncidenceCore

noncomputable section
namespace SmallLock.Incidence
open ContinuousBlooming.Drawings.Integer
open Gate FiniteDrawing SaddleShell
open scoped Classical

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {n v t : ℕ}
variable {w : Rows n v t} {tri quad : ℕ} {root : Fin n} {parent depth : Fin n → Fin n}
    {around : Fin v → List (Fin n)} {along : Fin t → List (Fin n)} {base : Fin t → Fin v}
    {D : Data (Fin n)}

theorem Certificate.realize (c : Certificate w tri quad root parent depth around along base)
    (P : Fin v → Point) (Q : Fin t → Point)
    (hp : Function.Injective P) (hq : Function.Injective Q)
    (hd : ∀ i, D i = ((w i).map (fun a => (P a.1, Q a.2))).toFinset) :
    Sphere D ∧ Links D ∧ Net D ∧ (nodes D).card = v ∧
    (∀ i, (Gate.corners D i).card = (w i).length ∧ (targets D i).card = (w i).length) ∧
    (Finset.univ.filter (fun i => (Gate.corners D i).card = 3)).card = tri ∧
    (Finset.univ.filter (fun i => (Gate.corners D i).card = 4)).card = quad := by
  have cs (i) : Gate.corners D i = (src w i).image P := by
    rw [Gate.corners, hd, List.toFinset_map, Finset.image_image, src, Finset.image_image]
    rfl
  have ts (i) : targets D i = (dst w i).image Q := by
    rw [targets, hd, List.toFinset_map, Finset.image_image, dst, Finset.image_image]
    rfl
  have cv (i x) : P x ∈ Gate.corners D i ↔ x ∈ src w i := by
    rw [cs]
    constructor
    · intro h
      obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp h
      rwa [← hp eq]
    · exact Finset.mem_image_of_mem _
  have co (i j) : common D i j = (src w i ∩ src w j).image P := by
    rw [common, cs, cs, Finset.image_inter _ _ hp]
  have jo (i j) : joint D i j ↔ adjacent (src w) i j := by
    rw [joint, co, Finset.card_image_of_injective _ hp]
  have he (i j) : hinge D i j ↔ adjacent (dst w) i j := by
    rw [hinge, ts, ts, ← Finset.image_inter _ _ hq, Finset.card_image_of_injective _ hq]
  have nn : (nodes D).card = v := by
    have ne : nodes D = (Finset.univ.biUnion (src w)).image P := by
      rw [nodes, Finset.biUnion_image]
      exact congrArg (fun f => Finset.univ.biUnion f) (funext cs)
    rw [ne, Finset.card_image_of_injective _ hp, c.used]
  have counts (i) : (Gate.corners D i).card = (w i).length ∧
      (targets D i).card = (w i).length := by
    rw [cs, ts, Finset.card_image_of_injective _ hp, Finset.card_image_of_injective _ hq]
    exact c.counts i
  have sizes (k : ℕ) : Finset.univ.filter (fun i => (Gate.corners D i).card = k) =
      Finset.univ.filter (fun i => (w i).length = k) := by
    apply Finset.filter_congr
    intro i _
    rw [(counts i).1]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, nn, counts, ?_, ?_⟩
  · intro i p h
    rw [cs] at h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    rw [← c.twice i x hx]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    rw [jo, cv]
    exact ⟨fun hj => ⟨hj.1, hx, hj.2⟩, fun hj => ⟨hj.1, hj.2.2⟩⟩
  · intro i j k hij hik eq
    rw [co, co] at eq
    exact c.pairs i j ((jo i j).mp hij) k ((jo i k).mp hik) (Finset.image_injective hp eq)
  · rw [nn, Fintype.card_fin]
    have sum : (∑ i, (Gate.corners D i).card) = ∑ i, (w i).length :=
      Finset.sum_congr rfl fun i _ => (counts i).1
    rw [sum]
    exact c.euler
  · intro i j p hi hj
    rw [cs] at hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    apply viaWalk _ (c.fans x) (c.fanCover i x hx) (c.fanCover j x ((cv j x).mp hj))
    intro a b hab
    have ha := (cv a x).mpr hab.2.1
    have hb := (cv b x).mpr hab.2.2
    exact ⟨⟨(jo a b).mpr hab.1, ha, hb⟩, ⟨(jo b a).mpr (reverse hab.1), hb, ha⟩⟩
  · apply connected parent depth root
    intro i
    rcases c.descent i with h | ⟨e, d⟩
    · exact Or.inl h
    · exact Or.inr ⟨(he _ _).mpr e, (he _ _).mpr (reverse e), d⟩
  · apply backtrack parent depth
    exact fun i j e => c.oriented i j ((he i j).mp e)
  · intro i j p hi q hj eq
    rw [hd, List.mem_toFinset, List.mem_map] at hi hj
    obtain ⟨⟨u, y⟩, ha, rfl⟩ := hi
    obtain ⟨⟨z, y'⟩, hb, rfl⟩ := hj
    change Q y = Q y' at eq
    obtain rfl := hq eq
    obtain ⟨hu, ai⟩ := c.pathCover i (u, y) ha
    obtain ⟨hz, aj⟩ := c.pathCover j (z, y) hb
    change u = base y at hu
    change z = base y at hz
    subst u z
    refine ⟨rfl, ?_⟩
    have pair (l : Fin n) (hl : (base y, y) ∈ w l) : (P (base y), Q y) ∈ D l := by
      rw [hd, List.mem_toFinset, List.mem_map]
      exact ⟨(base y, y), hl, rfl⟩
    apply viaWalk _ (c.paths y) ai aj
    intro a b hab
    have h₁ := pair a hab.2.1
    have h₂ := pair b hab.2.2
    exact ⟨⟨(he _ _).mpr hab.1, h₁, h₂⟩, ⟨(he _ _).mpr (reverse hab.1), h₂, h₁⟩⟩
  · rw [sizes, c.triangles]
  · rw [sizes, c.quadrangles]

end SmallLock.Incidence
end
