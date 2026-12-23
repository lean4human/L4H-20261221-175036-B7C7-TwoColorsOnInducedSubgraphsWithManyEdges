import InducedCount

namespace StarGroups

noncomputable def twoDrawSet {N k h : ℕ} (c : Label N k h → Bool) (color : Bool)
    (first second : Fin k → Fin h) : Finset (Vertex N k h) := by
  classical
  exact Finset.univ.filter fun v =>
    match v with
    | .inl _ => False
    | .inr (.inl (i,j)) =>
      c (.inr ((i,j),first j)) = color ∧ c (.inr ((i,j),second j)) = color
    | .inr (.inr (j,u)) => u = first j ∨ u = second j

theorem no_spoke {N k h} (c : Label N k h → Bool) (color : Bool)
    (first second : Fin k → Fin h) (i : Fin N) (j : Fin k) :
    ¬ active (twoDrawSet c color first second) (.inl (i,j)) := by
  simp [active, ends, twoDrawSet, center]

theorem two_active {N k h} (c : Label N k h → Bool) (color : Bool)
    (first second : Fin k → Fin h) (i : Fin N) (j : Fin k) (u : Fin h) :
    active (twoDrawSet c color first second) (.inr ((i,j),u)) ↔
      (u = first j ∨ u = second j) ∧
      c (.inr ((i,j),first j)) = color ∧ c (.inr ((i,j),second j)) = color := by
  simp [active, ends, twoDrawSet, external, leaf]

theorem twoDraw_mono {N k h} (c : Label N k h → Bool) (color : Bool)
    (first second : Fin k → Fin h) (a : Label N k h)
    (ha : active (twoDrawSet c color first second) a) : c a = color := by
  rcases a with ⟨i,j⟩ | ⟨⟨i,j⟩,u⟩
  · exact (no_spoke c color first second i j ha).elim
  · obtain ⟨hu,hf,hs⟩ := (two_active c color first second i j u).mp ha
    rcases hu with rfl|rfl
    · exact hf
    · exact hs

end StarGroups
