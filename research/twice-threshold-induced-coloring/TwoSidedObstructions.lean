import Target
import Mathlib

namespace LargeInducedSubgraphs

abbrev Edge (n : ℕ) := Fin n × Fin n

/-- When there are exactly twice the threshold many edges, two mutually
obstructing prescribed color classes can be extended to balanced classes. -/
theorem color_of_two_sided_obstructions {n m : ℕ} {E R₀ B₀ : Finset (Edge n)}
    (total : E.card = 2*m)
    (red_mem : R₀ ⊆ E) (blue_mem : B₀ ⊆ E)
    (red_size : R₀.card ≤ m) (blue_size : B₀.card ≤ m) (disjoint : Disjoint R₀ B₀)
    (red_block : ∀ S, R₀ ⊆ edgesInside E S → (edgesInside E S ∩ B₀).Nonempty)
    (blue_block : ∀ S, B₀ ⊆ edgesInside E S → (edgesInside E S ∩ R₀).Nonempty) :
    ∃ c : Edge n → Bool, ∀ S, m ≤ (edgesInside E S).card →
      ∃ e ∈ edgesInside E S, ∃ f ∈ edgesInside E S, c e ≠ c f := by
  have red_room : R₀ ⊆ E \ B₀ := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨red_mem he, fun b => Finset.disjoint_left.mp disjoint he b⟩
  have room : m ≤ (E \ B₀).card := by
    rw [Finset.card_sdiff_of_subset blue_mem, total]
    omega
  obtain ⟨R, includes, avoids, cardR⟩ :=
    Finset.exists_subsuperset_card_eq red_room red_size room
  have within : R ⊆ E := avoids.trans Finset.sdiff_subset
  have withinB : B₀ ⊆ E \ R := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨blue_mem he, fun red => (Finset.mem_sdiff.mp (avoids red)).2 he⟩
  have cardB : (E \ R).card = m := by
    rw [Finset.card_sdiff_of_subset within, total, cardR]
    omega
  refine ⟨fun e => decide (e ∈ R), ?_⟩
  intro S many
  have notRed : ¬ edgesInside E S ⊆ R := by
    intro h
    have eq := Finset.eq_of_subset_of_card_le h (cardR.symm ▸ many)
    obtain ⟨b, hb⟩ := red_block S (eq ▸ includes)
    exact (Finset.mem_sdiff.mp (withinB (Finset.mem_inter.mp hb).2)).2 (h (Finset.mem_inter.mp hb).1)
  have notBlue : ¬ edgesInside E S ⊆ E \ R := by
    intro h
    have eq := Finset.eq_of_subset_of_card_le h (cardB.symm ▸ many)
    obtain ⟨r, hr⟩ := blue_block S (eq ▸ withinB)
    exact (Finset.mem_sdiff.mp (h (Finset.mem_inter.mp hr).1)).2 (includes (Finset.mem_inter.mp hr).2)
  obtain ⟨e, he, heR⟩ := Finset.not_subset.mp notRed
  obtain ⟨f, hf, hfB⟩ := Finset.not_subset.mp notBlue
  have hfR : f ∈ R := by
    by_contra no
    exact hfB (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hf).1, no⟩)
  exact ⟨e, he, f, hf, by simp [heR, hfR]⟩

def joins {n : ℕ} (edge : Edge n) (u v : Fin n) : Prop :=
  (edge.1 = u ∧ edge.2 = v) ∨ (edge.1 = v ∧ edge.2 = u)

private theorem bothEndpoints {n : ℕ} {E : Finset (Edge n)} {S : Finset (Fin n)}
    {edge : Edge n} {u v : Fin n}
    (h : joins edge u v) (inside : edge ∈ edgesInside E S) : u ∈ S ∧ v ∈ S := by
  have hmem := (Finset.mem_filter.mp inside).2
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simpa [h₁,h₂] using hmem
  · exact ⟨h₂ ▸ hmem.2, h₁ ▸ hmem.1⟩

private theorem insideOfEndpoints {n : ℕ} {E : Finset (Edge n)} {S : Finset (Fin n)}
    {edge : Edge n} {u v : Fin n} (h : joins edge u v)
    (edge_mem : edge ∈ E) (hu : u ∈ S) (hv : v ∈ S) : edge ∈ edgesInside E S := by
  apply Finset.mem_filter.mpr
  refine ⟨edge_mem, ?_⟩
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [h₁,h₂,hu,hv]
  · simp [h₁,h₂,hu,hv]

/-- The four edges of the path alternate in the two prescribed color classes. -/
theorem color_of_four_edge_path {n m : ℕ} {E : Finset (Edge n)} {a b c d e : Fin n}
    (edges : Fin 4 → Edge n) (injective : Function.Injective edges)
    (mem : ∀ i, edges i ∈ E)
    (ab : joins (edges 0) a b) (bc : joins (edges 1) b c)
    (cd : joins (edges 2) c d) (de : joins (edges 3) d e)
    (total : E.card = 2*m) (two : 2 ≤ m) :
    ∃ color : Edge n → Bool, ∀ S, m ≤ (edgesInside E S).card →
      ∃ i ∈ edgesInside E S, ∃ j ∈ edgesInside E S, color i ≠ color j := by
  have unique (i j : Fin 4) (different : i ≠ j) : edges i ≠ edges j :=
    fun h => different (injective h)
  apply color_of_two_sided_obstructions (R₀ := {edges 0, edges 2}) (B₀ := {edges 1, edges 3})
    total
  · simp [Finset.insert_subset_iff, mem]
  · simp [Finset.insert_subset_iff, mem]
  · simpa [unique 0 2 (by decide)] using two
  · simpa [unique 1 3 (by decide)] using two
  · simp [Finset.disjoint_left, unique 0 1 (by decide), unique 0 3 (by decide),
      unique 2 1 (by decide), unique 2 3 (by decide)]
  · intro S hs
    have hb := (bothEndpoints ab (hs (by simp))).2
    have hc := (bothEndpoints cd (hs (by simp))).1
    exact ⟨edges 1, Finset.mem_inter.mpr ⟨insideOfEndpoints bc (mem 1) hb hc, by simp⟩⟩
  · intro S hs
    have hc := (bothEndpoints bc (hs (by simp))).2
    have hd := (bothEndpoints de (hs (by simp))).1
    exact ⟨edges 2, Finset.mem_inter.mpr ⟨insideOfEndpoints cd (mem 2) hc hd, by simp⟩⟩

/-- Color two edge-disjoint triangles with opposite majorities. -/
theorem color_of_edge_disjoint_triangles {n m : ℕ} {E : Finset (Edge n)}
    {a b c d e f : Fin n} (edges : Fin 6 → Edge n) (injective : Function.Injective edges)
    (mem : ∀ i, edges i ∈ E)
    (ab : joins (edges 0) a b) (bc : joins (edges 1) b c) (ac : joins (edges 2) a c)
    (de : joins (edges 3) d e) (ef : joins (edges 4) e f) (df : joins (edges 5) d f)
    (total : E.card = 2*m) (three : 3 ≤ m) :
    ∃ color : Edge n → Bool, ∀ S, m ≤ (edgesInside E S).card →
      ∃ i ∈ edgesInside E S, ∃ j ∈ edgesInside E S, color i ≠ color j := by
  have unique (i j : Fin 6) (different : i ≠ j) : edges i ≠ edges j :=
    fun h => different (injective h)
  apply color_of_two_sided_obstructions (R₀ := {edges 0, edges 1, edges 5})
    (B₀ := {edges 2, edges 3, edges 4}) total
  · simp [Finset.insert_subset_iff, mem]
  · simp [Finset.insert_subset_iff, mem]
  · simpa [unique 0 1 (by decide), unique 0 5 (by decide), unique 1 5 (by decide)] using three
  · simpa [unique 2 3 (by decide), unique 2 4 (by decide), unique 3 4 (by decide)] using three
  · simp [Finset.disjoint_left, unique 0 2 (by decide), unique 0 3 (by decide),
      unique 0 4 (by decide), unique 1 2 (by decide), unique 1 3 (by decide),
      unique 1 4 (by decide), unique 5 2 (by decide), unique 5 3 (by decide), unique 5 4 (by decide)]
  · intro S hs
    have ha := (bothEndpoints ab (hs (by simp))).1
    have hc := (bothEndpoints bc (hs (by simp))).2
    exact ⟨edges 2, Finset.mem_inter.mpr ⟨insideOfEndpoints ac (mem 2) ha hc, by simp⟩⟩
  · intro S hs
    have hd := (bothEndpoints de (hs (by simp))).1
    have hf := (bothEndpoints ef (hs (by simp))).2
    exact ⟨edges 5, Finset.mem_inter.mpr ⟨insideOfEndpoints df (mem 5) hd hf, by simp⟩⟩

end LargeInducedSubgraphs

#print axioms LargeInducedSubgraphs.color_of_four_edge_path

#print axioms LargeInducedSubgraphs.color_of_edge_disjoint_triangles
