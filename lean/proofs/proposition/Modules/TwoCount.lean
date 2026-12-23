import TwoDraw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace StarGroups

def hitPair {N k h} (c : Label N k h → Bool) (color : Bool)
    (first second : Fin k → Fin h) (ij : Fin N × Fin k) : Prop :=
  c (.inr (ij,first ij.2)) = color ∧ c (.inr (ij,second ij.2)) = color

instance {N k h} (c : Label N k h → Bool) (color : Bool)
    (first second : Fin k → Fin h) : DecidablePred (hitPair c color first second) :=
  fun ij => inferInstanceAs (Decidable
    (c (.inr (ij,first ij.2)) = color ∧ c (.inr (ij,second ij.2)) = color))

theorem two_count {N k h n} (e : Vertex N k h ≃ Fin n)
    (c : Label N k h → Bool) (color : Bool) (first second : Fin k → Fin h)
    (hne : ∀ j, first j ≠ second j) :
    (edgesInside (edgeSet e) ((twoDrawSet c color first second).map e.toEmbedding)).card =
      2 * (Finset.univ.filter (hitPair c color first second)).card := by
  classical
  rw [induced_card]
  let A := Finset.univ.filter (hitPair c color first second)
  let f : (Fin N × Fin k) ↪ Label N k h :=
    ⟨fun ij => .inr (ij, first ij.2), by intro a b h; simpa using congrArg Prod.fst (Sum.inr.inj h)⟩
  let g : (Fin N × Fin k) ↪ Label N k h :=
    ⟨fun ij => .inr (ij, second ij.2), by intro a b h; simpa using congrArg Prod.fst (Sum.inr.inj h)⟩
  have he : Finset.univ.filter (active (twoDrawSet c color first second)) =
      A.map f ∪ A.map g := by
    ext x
    rcases x with ⟨i,j⟩ | ⟨⟨i,j⟩,u⟩
    · simp [A,f,g,no_spoke]
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and,two_active,
        Finset.mem_union,Finset.mem_map,A,f,g,hitPair]
      constructor
      · rintro ⟨hu,hf,hs⟩
        rcases hu with rfl|rfl
        · exact Or.inl ⟨(i,j),⟨hf,hs⟩,rfl⟩
        · exact Or.inr ⟨(i,j),⟨hf,hs⟩,rfl⟩
      · rintro (⟨ij,hp,he⟩ | ⟨ij,hp,he⟩)
        · change Sum.inr (ij,first ij.2) = Sum.inr ((i,j),u) at he
          have he' := Sum.inr.inj he
          have hij : ij = (i,j) := congrArg Prod.fst he'
          subst ij
          exact ⟨Or.inl (congrArg Prod.snd he').symm,hp⟩
        · change Sum.inr (ij,second ij.2) = Sum.inr ((i,j),u) at he
          have he' := Sum.inr.inj he
          have hij : ij = (i,j) := congrArg Prod.fst he'
          subst ij
          exact ⟨Or.inr (congrArg Prod.snd he').symm,hp⟩
  have hd : Disjoint (A.map f) (A.map g) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨ij,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨uv,_,he⟩ := Finset.mem_map.mp hy
    change Sum.inr (uv, second uv.2) = Sum.inr (ij, first ij.2) at he
    have hp := Sum.inr.inj he
    have hv : uv=ij := congrArg Prod.fst hp
    subst uv
    exact hne ij.2 (congrArg Prod.snd hp).symm
  rw [he, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]
  change A.card+A.card=2*A.card
  omega

end StarGroups
