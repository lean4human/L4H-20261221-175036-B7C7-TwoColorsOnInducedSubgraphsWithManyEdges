import OneCount
import TwoCount
import Mathlib.Tactic

namespace StarGroups

def GoodFrozen {n : ℕ} (E : Finset (Fin n × Fin n)) (m : ℕ)
    (color : Fin n × Fin n → Bool) : Prop :=
  ∀ S : Finset (Fin n), m ≤ (edgesInside E S).card →
    ∃ x ∈ edgesInside E S, ∃ y ∈ edgesInside E S, color x ≠ color y

theorem mono_budget {N k h n m} (e : Vertex N k h ≃ Fin n)
    (color : Fin n × Fin n → Bool) (good : GoodFrozen (edgeSet e) m color)
    (S : Finset (Vertex N k h)) (target : Bool)
    (mono : ∀ a : Label N k h, active S a → color (store e a) = target) :
    (edgesInside (edgeSet e) (S.map e.toEmbedding)).card < m := by
  by_contra! hc
  obtain ⟨x,hx,y,hy,hne⟩ := good (S.map e.toEmbedding) hc
  rw [induced_eq] at hx hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
  exact hne ((mono a (Finset.mem_filter.mp ha).2).trans
    (mono b (Finset.mem_filter.mp hb).2).symm)

theorem two_budget {N k h n m} (e : Vertex N k h ≃ Fin n)
    (color : Fin n × Fin n → Bool) (good : GoodFrozen (edgeSet e) m color)
    (target : Bool) (first second : Fin k → Fin h) (hne : ∀ j, first j ≠ second j) :
    2 * (Finset.univ.filter (hitPair (color ∘ store e) target first second)).card < m := by
  rw [← two_count e _ _ _ _ hne]
  exact mono_budget e color good _ target
    (fun a ha => twoDraw_mono (color ∘ store e) target first second a ha)

theorem one_budget {N k h n m} (e : Vertex N k h ≃ Fin n)
    (color : Fin n × Fin n → Bool) (good : GoodFrozen (edgeSet e) m color)
    (target : Bool) (chosen : Fin k → Fin h) (takeCenter : Fin N → Bool) :
    (Finset.univ.filter (spokeHit (color ∘ store e) target chosen takeCenter)).card +
      (Finset.univ.filter (leafHit (color ∘ store e) target chosen takeCenter)).card < m := by
  rw [← one_count e _ _ _ _]
  exact mono_budget e color good _ target
    (fun a ha => oneDraw_mono (color ∘ store e) target chosen takeCenter a ha)

end StarGroups
