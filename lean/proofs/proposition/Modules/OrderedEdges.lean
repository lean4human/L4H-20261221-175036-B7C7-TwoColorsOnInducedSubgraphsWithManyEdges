import StarGroups
import Mathlib.Data.Fintype.EquivFin

namespace StarGroups

def ordered {n : ℕ} (x y : Fin n) : Fin n × Fin n :=
  if x < y then (x,y) else (y,x)

theorem ordered_lt {n : ℕ} {x y : Fin n} (h : x ≠ y) :
    (ordered x y).1 < (ordered x y).2 := by
  unfold ordered
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt ‹¬ x < y›) h.symm

theorem ordered_ends {N k h n : ℕ} (e : Vertex N k h ≃ Fin n)
    (a b : Label N k h)
    (he : ordered (e (ends a).1) (e (ends a).2) =
      ordered (e (ends b).1) (e (ends b).2)) : a = b := by
  have hfalse : ∀ a b : Label N k h, (ends a).1 ≠ (ends b).2 := by
    intro x y heq
    have hx := congrArg isLeaf heq
    rw [(ends_partition x).1, (ends_partition y).2] at hx
    contradiction
  unfold ordered at he
  split at he <;> split at he
  · exact ends_injective (Prod.ext (e.injective (congrArg Prod.fst he))
      (e.injective (congrArg Prod.snd he)))
  · exact (hfalse a b (e.injective (congrArg Prod.fst he))).elim
  · exact (hfalse b a (e.injective (congrArg Prod.fst he).symm)).elim
  · exact ends_injective (Prod.ext (e.injective (congrArg Prod.snd he))
      (e.injective (congrArg Prod.fst he)))

def store {N k h n : ℕ} (e : Vertex N k h ≃ Fin n) :
    Label N k h ↪ (Fin n × Fin n) :=
  ⟨fun a => ordered (e (ends a).1) (e (ends a).2), fun a b he => ordered_ends e a b he⟩

def edgeSet {N k h n : ℕ} (e : Vertex N k h ≃ Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.map (store e)

theorem admissible {N k h n : ℕ} (e : Vertex N k h ≃ Fin n)
    (x : Fin n × Fin n) (hx : x ∈ edgeSet e) : x.1 < x.2 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
  exact ordered_lt (fun he => ends_ne a (e.injective he))

end StarGroups
