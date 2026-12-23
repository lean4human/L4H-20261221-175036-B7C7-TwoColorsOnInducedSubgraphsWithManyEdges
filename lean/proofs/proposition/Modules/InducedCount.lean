import OrderedEdges

namespace StarGroups

def active {N k h} (S : Finset (Vertex N k h)) (a : Label N k h) : Prop :=
  (ends a).1 ∈ S ∧ (ends a).2 ∈ S

instance {N k h} (S : Finset (Vertex N k h)) : DecidablePred (active S) :=
  fun a => inferInstanceAs (Decidable ((ends a).1 ∈ S ∧ (ends a).2 ∈ S))

theorem store_active {N k h n} (e : Vertex N k h ≃ Fin n)
    (S : Finset (Vertex N k h)) (a : Label N k h) :
    active S a ↔ (store e a).1 ∈ S.map e.toEmbedding ∧ (store e a).2 ∈ S.map e.toEmbedding := by
  simp only [store, Function.Embedding.coeFn_mk, ordered]
  split <;> simp [active, and_comm]

theorem induced_eq {N k h n} (e : Vertex N k h ≃ Fin n) (S : Finset (Vertex N k h)) :
    edgesInside (edgeSet e) (S.map e.toEmbedding) =
      (Finset.univ.filter (active S)).map (store e) := by
  ext a
  simp only [edgesInside, edgeSet, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨b,rfl⟩,hb⟩
    exact ⟨b,(store_active e S b).mpr (by simpa only [Finset.mem_map] using hb),rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨⟨b,rfl⟩,by simpa only [Finset.mem_map] using (store_active e S b).mp hb⟩

theorem induced_card {N k h n} (e : Vertex N k h ≃ Fin n) (S : Finset (Vertex N k h)) :
    (edgesInside (edgeSet e) (S.map e.toEmbedding)).card =
      (Finset.univ.filter (active S)).card := by
  rw [induced_eq, Finset.card_map]

end StarGroups
