import TwoSidedObstructions

namespace LargeInducedSubgraphs

private theorem card_le_of_inter_le {α : Type*} [DecidableEq α]
    {inside full prescribed : Finset α} {bound : ℕ}
    (subset : inside ⊆ full) (prescribedSubset : prescribed ⊆ full)
    (cap : (inside ∩ prescribed).card ≤ bound) :
    inside.card ≤ full.card - prescribed.card + bound := by
  have outside := Finset.card_le_card (Finset.sdiff_subset_sdiff_left subset
    (u := prescribed))
  rw [Finset.card_sdiff_of_subset prescribedSubset] at outside
  have split := Finset.card_sdiff_add_card_inter inside prescribed
  omega

/-- Bounds on the prescribed colors can be extended to the whole graph by
    allocating the remaining edges within the unused room for each color. -/
theorem color_of_prescribed_bounds {n m r b : ℕ} {E R₀ B₀ : Finset (Edge n)}
    (redMem : R₀ ⊆ E) (blueMem : B₀ ⊆ E) (disjoint : Disjoint R₀ B₀)
    (redRoom : r + 1 ≤ m) (blueRoom : b + 1 ≤ m)
    (total : E.card ≤ R₀.card + (m - 1 - r) + B₀.card + (m - 1 - b))
    (redBound : ∀ S, Disjoint (edgesInside E S) B₀ → (edgesInside E S ∩ R₀).card ≤ r)
    (blueBound : ∀ S, Disjoint (edgesInside E S) R₀ → (edgesInside E S ∩ B₀).card ≤ b) :
    ∃ color : Edge n → Bool, ∀ S, m ≤ (edgesInside E S).card →
      ∃ e ∈ edgesInside E S, ∃ f ∈ edgesInside E S, color e ≠ color f := by
  let redSize := min (R₀.card + (m - 1 - r)) (E \ B₀).card
  have available : R₀ ⊆ E \ B₀ := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨redMem he, fun hb => Finset.disjoint_left.mp disjoint he hb⟩
  have redLower : R₀.card ≤ redSize :=
    le_min (by omega) (Finset.card_le_card available)
  obtain ⟨R, redSeed, redAllowed, cardR⟩ :=
    Finset.exists_subsuperset_card_eq available redLower (min_le_right _ _)
  have redSubset : R ⊆ E := redAllowed.trans Finset.sdiff_subset
  have blueSeed : B₀ ⊆ E \ R := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨blueMem he, fun hr => (Finset.mem_sdiff.mp (redAllowed hr)).2 he⟩
  have redLimit : R.card ≤ R₀.card + (m - 1 - r) := by
    rw [cardR]
    exact min_le_left _ _
  have blueLimit : (E \ R).card ≤ B₀.card + (m - 1 - b) := by
    rw [Finset.card_sdiff_of_subset redSubset, cardR]
    dsimp [redSize]
    rw [Finset.card_sdiff_of_subset blueMem]
    omega
  refine ⟨fun e => decide (e ∈ R), ?_⟩
  intro S many
  have notRed : ¬ edgesInside E S ⊆ R := by
    intro h
    have noBlue : Disjoint (edgesInside E S) B₀ := by
      rw [Finset.disjoint_left]
      exact fun e he hb => (Finset.mem_sdiff.mp (redAllowed (h he))).2 hb
    have cap := card_le_of_inter_le h redSeed (redBound S noBlue)
    have seedCard := Finset.card_le_card redSeed
    omega
  have notBlue : ¬ edgesInside E S ⊆ E \ R := by
    intro h
    have noRed : Disjoint (edgesInside E S) R₀ := by
      rw [Finset.disjoint_left]
      exact fun e he hr => (Finset.mem_sdiff.mp (h he)).2 (redSeed hr)
    have cap := card_le_of_inter_le h blueSeed (blueBound S noRed)
    have seedCard := Finset.card_le_card blueSeed
    omega
  obtain ⟨e, he, heR⟩ := Finset.not_subset.mp notRed
  obtain ⟨f, hf, hfB⟩ := Finset.not_subset.mp notBlue
  have hfR : f ∈ R := by
    by_contra no
    exact hfB (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hf).1, no⟩)
  exact ⟨e, he, f, hf, by simp [heR, hfR]⟩

end LargeInducedSubgraphs

#print axioms LargeInducedSubgraphs.color_of_prescribed_bounds
