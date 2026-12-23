import InducedCount
import Mathlib.Data.Finset.Filter

namespace StarGroups

/-- At each star, take its center or omit it. A leaf is included exactly when
its external edge is the target color and its spoke, if selected, has that color. -/
noncomputable def oneDrawSet {N k h : ℕ} (c : Label N k h → Bool) (color : Bool)
    (chosen : Fin k → Fin h) (takeCenter : Fin N → Bool) : Finset (Vertex N k h) := by
  classical
  exact
    Finset.univ.filter fun v =>
      match v with
      | .inl i => takeCenter i = true
      | .inr (.inl (i,j)) =>
        c (.inr ((i,j),chosen j)) = color ∧
          (takeCenter i = true → c (.inl (i,j)) = color)
      | .inr (.inr (j,u)) => u = chosen j

theorem active_spoke {N k h} (c : Label N k h → Bool) (color : Bool)
    (chosen : Fin k → Fin h) (takeCenter : Fin N → Bool) (i : Fin N) (j : Fin k) :
    active (oneDrawSet c color chosen takeCenter) (.inl (i,j)) ↔
      takeCenter i = true ∧ c (.inl (i,j)) = color ∧
        c (.inr ((i,j),chosen j)) = color := by
  simp only [active, ends, oneDrawSet, center, leaf, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem active_external {N k h} (c : Label N k h → Bool) (color : Bool)
    (chosen : Fin k → Fin h) (takeCenter : Fin N → Bool)
    (i : Fin N) (j : Fin k) (u : Fin h) :
    active (oneDrawSet c color chosen takeCenter) (.inr ((i,j),u)) ↔
      u = chosen j ∧ c (.inr ((i,j),chosen j)) = color ∧
          (takeCenter i = true → c (.inl (i,j)) = color) := by
  simp only [active, ends, oneDrawSet, external, leaf, Finset.mem_filter, Finset.mem_univ, true_and]

theorem oneDraw_mono {N k h} (c : Label N k h → Bool) (color : Bool)
    (chosen : Fin k → Fin h) (takeCenter : Fin N → Bool)
    (a : Label N k h) (ha : active (oneDrawSet c color chosen takeCenter) a) :
    c a = color := by
  rcases a with ⟨i,j⟩ | ⟨⟨i,j⟩,u⟩
  · exact ((active_spoke c color chosen takeCenter i j).mp ha).2.1
  · obtain ⟨rfl,hc,_⟩ := (active_external c color chosen takeCenter i j u).mp ha
    exact hc

end StarGroups
