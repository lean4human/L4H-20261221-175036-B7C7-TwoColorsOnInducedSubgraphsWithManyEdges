import TwoSidedObstructions

namespace LargeInducedSubgraphs

def incident {n : ℕ} (e : Edge n) (v : Fin n) : Prop := e.1 = v ∨ e.2 = v

instance {n : ℕ} (e : Edge n) (v : Fin n) : Decidable (incident e v) := by
  unfold incident
  infer_instance

def incidentEdges {n : ℕ} (E : Finset (Edge n)) (v : Fin n) : Finset (Edge n) :=
  E.filter (fun e => incident e v)

private theorem sum_incident_card {n : ℕ} (V : Finset (Fin n)) (E : Finset (Edge n))
    (ordered : ∀ e ∈ E, e.1 < e.2) (supports : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) :
    (∑ v ∈ V, (incidentEdges E v).card) = 2 * E.card := by
  have two (e : Edge n) (he : e ∈ E) : (V.filter (incident e)).card = 2 := by
    have setEq : V.filter (incident e) = {e.1,e.2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, incident]
      rcases supports e he with ⟨h₁,h₂⟩
      aesop
    rw [setEq, Finset.card_pair (ne_of_lt (ordered e he))]
  calc
    (∑ v ∈ V, (incidentEdges E v).card) =
        ∑ v ∈ V, ∑ e ∈ E, if incident e v then 1 else 0 := by
      simp only [incidentEdges, Finset.card_filter]
    _ = ∑ e ∈ E, ∑ v ∈ V, if incident e v then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.card_filter]
      exact two e he
    _ = 2 * E.card := by simp [Nat.mul_comm]

/-- Removing isolated vertices and leaves preserves strict edge excess. -/
theorem exists_core_with_large_degree {n : ℕ} (V : Finset (Fin n)) (E : Finset (Edge n))
    (ordered : ∀ e ∈ E, e.1 < e.2) (supports : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V)
    (excess : V.card < E.card) :
    ∃ F ⊆ E, (∀ v, 0 < (incidentEdges F v).card → 2 ≤ (incidentEdges F v).card) ∧
      ∃ v, 3 ≤ (incidentEdges F v).card := by
  classical
  induction size_eq : V.card using Nat.strong_induction_on generalizing V E with
  | h size ih =>
    by_cases small : ∃ v ∈ V, (incidentEdges E v).card ≤ 1
    · obtain ⟨v, hv, hdeg⟩ := small
      let F := E.filter (fun e => ¬ incident e v)
      have fsub : F ⊆ E := Finset.filter_subset _ _
      have cardV : (V.erase v).card + 1 = V.card := Finset.card_erase_add_one hv
      have dropped : (incidentEdges E v).card + F.card = E.card :=
        Finset.card_filter_add_card_filter_not (fun e => incident e v)
      have hF : ∀ e ∈ F, e.1 ∈ V.erase v ∧ e.2 ∈ V.erase v := by
        intro e he
        have hf := Finset.mem_filter.mp he
        have h₁ := (supports e hf.1).1
        have h₂ := (supports e hf.1).2
        exact ⟨Finset.mem_erase.mpr ⟨fun eq => hf.2 (Or.inl eq),h₁⟩,
          Finset.mem_erase.mpr ⟨fun eq => hf.2 (Or.inr eq),h₂⟩⟩
      obtain ⟨K, ksub, degrees⟩ :=
        ih (V.erase v).card (by omega) (V.erase v) F
          (fun e he => ordered e (fsub he)) hF (by omega) rfl
      exact ⟨K, ksub.trans fsub, degrees⟩
    · refine ⟨E, fun _ he => he, ?_, ?_⟩
      · intro v positive
        obtain ⟨e, he⟩ := Finset.card_pos.mp positive
        have h := Finset.mem_filter.mp he
        have hv : v ∈ V := by
          rcases h.2 with eq | eq
          · exact eq ▸ (supports e h.1).1
          · exact eq ▸ (supports e h.1).2
        by_contra! less
        exact small ⟨v, hv, by omega⟩
      · by_contra! degrees
        have sums : (∑ v ∈ V, (incidentEdges E v).card) ≤ ∑ _v ∈ V, 2 := by
          exact Finset.sum_le_sum (fun v _ => by have := degrees v; omega)
        rw [sum_incident_card V E ordered supports] at sums
        have comparison : 2 * E.card ≤ 2 * V.card := by
          simpa [Nat.mul_comm] using sums
        omega

private def other {n : ℕ} (edge : Edge n) (v : Fin n) : Fin n :=
  if edge.1 = v then edge.2 else edge.1

private theorem joins_other {n : ℕ} {edge : Edge n} {v : Fin n} (h : incident edge v) :
    joins edge v (other edge v) := by
  unfold other
  by_cases eq : edge.1 = v
  · simp [eq, joins]
  · have hv := h.resolve_left eq
    simp [eq, hv, joins]

private theorem joins_distinct {n : ℕ} {edge : Edge n} {u v : Fin n}
    (proper : edge.1 < edge.2) (h : joins edge u v) : u ≠ v := by
  grind [joins]

private theorem joins_symm {n : ℕ} {edge : Edge n} {u v : Fin n} (h : joins edge u v) :
    joins edge v u := by
  exact h.elim Or.inr Or.inl

private theorem joins_eq {n : ℕ} {left right : Edge n} {u v : Fin n}
    (orderL : left.1 < left.2) (orderR : right.1 < right.2)
    (hL : joins left u v) (hR : joins right u v) : left = right := by
  apply Prod.ext <;> grind [joins]

private theorem incident_left_of_joins {n : ℕ} {e : Edge n} {u v : Fin n}
    (h : joins e u v) : incident e u := by
  exact h.elim (fun a => Or.inl a.1) (fun a => Or.inr a.2)

private theorem not_incident_of_joins {n : ℕ} {e : Edge n} {u v w : Fin n}
    (h : joins e u v) (hu : u ≠ w) (hv : v ≠ w) : ¬ incident e w := by
  grind [joins, incident]

private theorem paired_edges {n : ℕ} {E : Finset (Edge n)} {v : Fin n}
    (many : 2 ≤ (incidentEdges E v).card) (forbidden : Edge n) :
    ∃ e ∈ incidentEdges E v, e ≠ forbidden := by
  have card : ({forbidden} : Finset (Edge n)).card < (incidentEdges E v).card := by
    simpa using (show 1 < (incidentEdges E v).card by omega)
  obtain ⟨e, he, diff⟩ := Finset.exists_mem_notMem_of_card_lt_card card
  exact ⟨e, he, by simpa using diff⟩

private theorem four_injective {α : Type*} {a b c d : α}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Function.Injective (![a,b,c,d] : Fin 4 → α) := by
  intro i j eq
  have ba := ab.symm
  have ca := ac.symm
  have da := ad.symm
  have cb := bc.symm
  have db := bd.symm
  have dc := cd.symm
  fin_cases i <;> fin_cases j <;> simp_all

theorem exists_four_edge_trail_in_core {n : ℕ} {F : Finset (Edge n)}
    (ordered : ∀ e ∈ F, e.1 < e.2)
    (core : ∀ v, 0 < (incidentEdges F v).card → 2 ≤ (incidentEdges F v).card)
    (v : Fin n) (three : 3 ≤ (incidentEdges F v).card) :
    ∃ a b c d e : Fin n, ∃ edges : Fin 4 → Edge n,
      Function.Injective edges ∧ (∀ i, edges i ∈ F) ∧
      joins (edges 0) a b ∧ joins (edges 1) b c ∧ joins (edges 2) c d ∧ joins (edges 3) d e := by
  obtain ⟨first, firstInc⟩ := Finset.card_pos.mp (show 0 < (incidentEdges F v).card by omega)
  obtain ⟨firstMem, firstTouch⟩ := Finset.mem_filter.mp firstInc
  let a := other first v
  have va : joins first v a := joins_other firstTouch
  have av : joins first a v := joins_symm va
  have neVA : v ≠ a := joins_distinct (ordered first firstMem) va
  have degreeA : 2 ≤ (incidentEdges F a).card :=
    core a (Finset.card_pos.mpr ⟨first, Finset.mem_filter.mpr ⟨firstMem,incident_left_of_joins av⟩⟩)
  obtain ⟨second, secondInc, secondNe⟩ := paired_edges degreeA first
  obtain ⟨secondMem, secondTouch⟩ := Finset.mem_filter.mp secondInc
  let b := other second a
  have ab : joins second a b := joins_other secondTouch
  have ba : joins second b a := joins_symm ab
  have neAB : a ≠ b := joins_distinct (ordered second secondMem) ab
  have neBV : b ≠ v := by
    intro eq
    exact secondNe (joins_eq (ordered second secondMem) (ordered first firstMem) (eq ▸ ab) av)
  have noSecondV : ¬ incident second v := not_incident_of_joins ab neVA.symm neBV
  by_cases closeTriangle : ∃ third ∈ F, joins third b v
  · obtain ⟨third, thirdMem, bv⟩ := closeTriangle
    have thirdNe : first ≠ third := by
      intro eq
      have vb : joins first v b := eq ▸ joins_symm bv
      exact neAB (by grind [joins])
    have cardPairs : ({first, third} : Finset (Edge n)).card < (incidentEdges F v).card := by
      rw [Finset.card_pair thirdNe]
      omega
    obtain ⟨fourth, fourthInc, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card cardPairs
    obtain ⟨fourthMem, fourthTouch⟩ := Finset.mem_filter.mp fourthInc
    let d := other fourth v
    have vd : joins fourth v d := joins_other fourthTouch
    have thirdTouch : incident third v := incident_left_of_joins (joins_symm bv)
    have fourthNeFirst : fourth ≠ first := fun eq => outside (by simp [eq])
    have fourthNeThird : fourth ≠ third := fun eq => outside (by simp [eq])
    have secondNeThird : second ≠ third := fun eq => noSecondV (eq ▸ thirdTouch)
    have secondNeFourth : second ≠ fourth := fun eq => noSecondV (eq ▸ fourthTouch)
    refine ⟨v,a,b,v,d,![first,second,third,fourth],
      four_injective secondNe.symm thirdNe fourthNeFirst.symm secondNeThird secondNeFourth fourthNeThird.symm,
      ?_, va, ab, bv, vd⟩
    intro i
    fin_cases i
    · exact firstMem
    · exact secondMem
    · exact thirdMem
    · exact fourthMem
  · have degreeB : 2 ≤ (incidentEdges F b).card :=
      core b (Finset.card_pos.mpr ⟨second, Finset.mem_filter.mpr ⟨secondMem,incident_left_of_joins ba⟩⟩)
    obtain ⟨third, thirdInc, thirdNe⟩ := paired_edges degreeB second
    obtain ⟨thirdMem, thirdTouch⟩ := Finset.mem_filter.mp thirdInc
    let c := other third b
    have bc : joins third b c := joins_other thirdTouch
    have neCV : c ≠ v := fun eq => closeTriangle ⟨third,thirdMem,eq ▸ bc⟩
    have noThirdV := not_incident_of_joins bc neBV neCV
    obtain ⟨fourth, fourthInc, fourthNe⟩ := paired_edges (by omega : 2 ≤ (incidentEdges F v).card) first
    obtain ⟨fourthMem, fourthTouch⟩ := Finset.mem_filter.mp fourthInc
    let d := other fourth v
    have dv : joins fourth d v := joins_symm (joins_other fourthTouch)
    have fourthNeSecond : fourth ≠ second := fun eq => noSecondV (eq ▸ fourthTouch)
    have fourthNeThird : fourth ≠ third := fun eq => noThirdV (eq ▸ fourthTouch)
    have firstNeThird : first ≠ third := fun eq => noThirdV (eq ▸ firstTouch)
    refine ⟨d,v,a,b,c,![fourth,first,second,third],
      four_injective fourthNe fourthNeSecond fourthNeThird secondNe.symm firstNeThird thirdNe.symm,
      ?_, dv, va, ab, bc⟩
    intro i
    fin_cases i
    · exact fourthMem
    · exact firstMem
    · exact secondMem
    · exact thirdMem

theorem color_twice_threshold {m : ℕ} {E : Finset (Edge (2*m-1))}
    (hm : 2 ≤ m) (ordered : ∀ e ∈ E, e.1 < e.2) (total : E.card = 2*m) :
    ∃ color : Edge (2*m-1) → Bool, ∀ S, m ≤ (edgesInside E S).card →
      ∃ i ∈ edgesInside E S, ∃ j ∈ edgesInside E S, color i ≠ color j := by
  have excess : (Finset.univ : Finset (Fin (2*m-1))).card < E.card := by
    simp [total, show 0 < 2*m by omega]
  obtain ⟨F, sub, core, v, three⟩ :=
    exists_core_with_large_degree Finset.univ E ordered (fun _ _ => by simp) excess
  obtain ⟨a,b,c,d,e,edges,inj,mem,ab,bc,cd,de⟩ :=
    exists_four_edge_trail_in_core (fun p hp => ordered p (sub hp)) core v three
  exact color_of_four_edge_path edges inj (fun i => sub (mem i)) ab bc cd de total hm

end LargeInducedSubgraphs

#print axioms LargeInducedSubgraphs.exists_core_with_large_degree

#print axioms LargeInducedSubgraphs.color_twice_threshold
