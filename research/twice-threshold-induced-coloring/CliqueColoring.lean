import ColorCapacity

namespace LargeInducedSubgraphs

private theorem card_inter_triple_le_one {α : Type*} [DecidableEq α]
    {F : Finset α} {a b c : α}
    (ab : ¬ (a ∈ F ∧ b ∈ F)) (ac : ¬ (a ∈ F ∧ c ∈ F)) (bc : ¬ (b ∈ F ∧ c ∈ F)) :
    (F ∩ {a,b,c}).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨hxF,hx⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyF,hy⟩ := Finset.mem_inter.mp hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | rfl | exfalso; exact ab ⟨hxF,hyF⟩ |
    exfalso; exact ab ⟨hyF,hxF⟩ | exfalso; exact ac ⟨hxF,hyF⟩ |
    exfalso; exact ac ⟨hyF,hxF⟩ | exfalso; exact bc ⟨hxF,hyF⟩ |
    exfalso; exact bc ⟨hyF,hxF⟩

/-- The red and blue paths of a four-clique each contribute at most one
    edge to any induced subgraph containing only that color. -/
theorem color_of_four_clique {n m : ℕ} {E : Finset (Edge n)} {a b c d : Fin n}
    (edges : Fin 6 → Edge n) (inj : Function.Injective edges)
    (mem : ∀ i, edges i ∈ E)
    (ab : joins (edges 0) a b) (bc : joins (edges 1) b c) (cd : joins (edges 2) c d)
    (ac : joins (edges 3) a c) (ad : joins (edges 4) a d) (bd : joins (edges 5) b d)
    (two : 2 ≤ m) (total : E.card ≤ 2*m+2) :
    ∃ color : Edge n → Bool, ∀ S, m ≤ (edgesInside E S).card →
      ∃ i ∈ edgesInside E S, ∃ j ∈ edgesInside E S, color i ≠ color j := by
  let R : Finset (Edge n) := {edges 0, edges 1, edges 2}
  let B : Finset (Edge n) := {edges 3, edges 4, edges 5}
  have distinct (i j : Fin 6) (h : i ≠ j) : edges i ≠ edges j := fun e => h (inj e)
  have rCard : R.card = 3 := by
    simp [R, distinct 0 1 (by decide), distinct 0 2 (by decide), distinct 1 2 (by decide)]
  have bCard : B.card = 3 := by
    simp [B, distinct 3 4 (by decide), distinct 3 5 (by decide), distinct 4 5 (by decide)]
  apply color_of_prescribed_bounds (R₀ := R) (B₀ := B) (r := 1) (b := 1)
  · simp [R, Finset.insert_subset_iff, mem]
  · simp [B, Finset.insert_subset_iff, mem]
  · simp [R, B, Finset.disjoint_left, or_imp, forall_and, inj.eq_iff]
  · exact two
  · exact two
  · rw [rCard, bCard]
    omega
  · intro S noBlue
    have outside (i : Fin 6) (hi : edges i ∈ B) (he : edges i ∈ edgesInside E S) :=
      Finset.disjoint_left.mp noBlue he hi
    apply card_inter_triple_le_one
    · rintro ⟨h₀,h₁⟩
      exact outside 3 (by simp [B]) (insideOfEndpoints ac (mem 3)
        (bothEndpoints ab h₀).1 (bothEndpoints bc h₁).2)
    · rintro ⟨h₀,h₂⟩
      exact outside 3 (by simp [B]) (insideOfEndpoints ac (mem 3)
        (bothEndpoints ab h₀).1 (bothEndpoints cd h₂).1)
    · rintro ⟨h₁,h₂⟩
      exact outside 5 (by simp [B]) (insideOfEndpoints bd (mem 5)
        (bothEndpoints bc h₁).1 (bothEndpoints cd h₂).2)
  · intro S noRed
    have outside (i : Fin 6) (hi : edges i ∈ R) (he : edges i ∈ edgesInside E S) :=
      Finset.disjoint_left.mp noRed he hi
    apply card_inter_triple_le_one
    · rintro ⟨h₃,h₄⟩
      exact outside 2 (by simp [R]) (insideOfEndpoints cd (mem 2)
        (bothEndpoints ac h₃).2 (bothEndpoints ad h₄).2)
    · rintro ⟨h₃,h₅⟩
      exact outside 0 (by simp [R]) (insideOfEndpoints ab (mem 0)
        (bothEndpoints ac h₃).1 (bothEndpoints bd h₅).1)
    · rintro ⟨h₄,h₅⟩
      exact outside 0 (by simp [R]) (insideOfEndpoints ab (mem 0)
        (bothEndpoints ad h₄).1 (bothEndpoints bd h₅).1)

end LargeInducedSubgraphs

#print axioms LargeInducedSubgraphs.color_of_four_clique
