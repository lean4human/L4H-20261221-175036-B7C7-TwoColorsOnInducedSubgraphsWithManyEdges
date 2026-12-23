import OneDraw

namespace StarGroups

def oneHit {N k h} (c : Label N k h → Bool) (color : Bool)
    (chosen : Fin k → Fin h) (ij : Fin N × Fin k) : Prop :=
  c (.inr (ij,chosen ij.2)) = color

instance {N k h} (c : Label N k h → Bool) (color : Bool) (chosen : Fin k → Fin h) :
    DecidablePred (oneHit c color chosen) := fun ij =>
  inferInstanceAs (Decidable (c (.inr (ij,chosen ij.2)) = color))

def spokeHit {N k h} (c : Label N k h → Bool) (color : Bool)
    (chosen : Fin k → Fin h) (takeCenter : Fin N → Bool) (ij : Fin N × Fin k) : Prop :=
  takeCenter ij.1 = true ∧ c (.inl ij) = color ∧ oneHit c color chosen ij

instance {N k h} (c : Label N k h → Bool) (color : Bool)
    (chosen : Fin k → Fin h) (takeCenter : Fin N → Bool) :
    DecidablePred (spokeHit c color chosen takeCenter) := by
  unfold spokeHit
  infer_instance

def leafHit {N k h} (c : Label N k h → Bool) (color : Bool)
    (chosen : Fin k → Fin h) (takeCenter : Fin N → Bool) (ij : Fin N × Fin k) : Prop :=
  oneHit c color chosen ij ∧ (takeCenter ij.1 = true → c (.inl ij) = color)

instance {N k h} (c : Label N k h → Bool) (color : Bool)
    (chosen : Fin k → Fin h) (takeCenter : Fin N → Bool) :
    DecidablePred (leafHit c color chosen takeCenter) := by
  unfold leafHit
  infer_instance

theorem one_count {N k h n} (e : Vertex N k h ≃ Fin n)
    (c : Label N k h → Bool) (color : Bool) (chosen : Fin k → Fin h)
    (takeCenter : Fin N → Bool) :
    (edgesInside (edgeSet e) ((oneDrawSet c color chosen takeCenter).map e.toEmbedding)).card =
      (Finset.univ.filter (spokeHit c color chosen takeCenter)).card +
      (Finset.univ.filter (leafHit c color chosen takeCenter)).card := by
  classical
  rw [induced_card]
  let f : (Fin N × Fin k) ↪ Label N k h := ⟨Sum.inl, Sum.inl_injective⟩
  let g : (Fin N × Fin k) ↪ Label N k h :=
    ⟨fun ij => .inr (ij, chosen ij.2), by intro a b h; simpa using congrArg Prod.fst (Sum.inr.inj h)⟩
  let A := Finset.univ.filter (spokeHit c color chosen takeCenter)
  let B := Finset.univ.filter (leafHit c color chosen takeCenter)
  have he : Finset.univ.filter (active (oneDrawSet c color chosen takeCenter)) =
      A.map f ∪ B.map g := by
    ext x
    rcases x with ⟨i,j⟩ | ⟨⟨i,j⟩,u⟩
    · simp [A,B,f,g,active_spoke,spokeHit,oneHit]
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and,active_external,
        Finset.mem_union,Finset.mem_map,A,B,f,g]
      constructor
      · rintro ⟨rfl,hc,hs⟩
        exact Or.inr ⟨(i,j), ⟨hc,hs⟩,rfl⟩
      · rintro (⟨ij,_,he⟩ | ⟨ij,hp,he⟩)
        · cases he
        · change Sum.inr (ij,chosen ij.2) = Sum.inr ((i,j),u) at he
          have he' := Sum.inr.inj he
          have hij : ij = (i,j) := congrArg Prod.fst he'
          subst ij
          exact ⟨(congrArg Prod.snd he').symm,hp⟩
  have hd : Disjoint (A.map f) (B.map g) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨ij,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨uv,_,he⟩ := Finset.mem_map.mp hy
    cases he
  rw [he, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]

end StarGroups
