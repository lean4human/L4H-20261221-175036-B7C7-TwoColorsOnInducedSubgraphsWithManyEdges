import FreezeBudget

namespace StarGroups

open scoped BigOperators

def picked {N k h} (c : Label N k h → Bool) (target : Bool)
    (choice : Fin k → Fin h) (i : Fin N) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => oneHit c target choice (i,j))).card

def pickedSpoke {N k h} (c : Label N k h → Bool) (target : Bool)
    (choice : Fin k → Fin h) (i : Fin N) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => c (.inl (i,j)) = target ∧ oneHit c target choice (i,j))).card

def better {N k h} (c : Label N k h → Bool) (target : Bool)
    (choice : Fin k → Fin h) (i : Fin N) : Bool :=
  decide (picked c target choice i ≤ 2 * pickedSpoke c target choice i)

theorem one_star_budget {N k h n m} (e : Vertex N k h ≃ Fin n)
    (color : Fin n × Fin n → Bool) (good : GoodFrozen (edgeSet e) m color)
    (target : Bool) (choice : Fin k → Fin h) :
    (∑ i : Fin N, max (picked (color ∘ store e) target choice i)
      (2 * pickedSpoke (color ∘ store e) target choice i)) < m := by
  classical
  let c := color ∘ store e
  let take := better c target choice
  have h := one_budget e color good target choice take
  change (Finset.univ.filter (spokeHit c target choice take)).card +
    (Finset.univ.filter (leafHit c target choice take)).card < m at h
  have sumcard (P : Fin N × Fin k → Prop) [DecidablePred P] :
      (Finset.univ.filter P).card =
        ∑ i : Fin N, (Finset.univ.filter (fun j : Fin k => P (i,j))).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [sumcard, sumcard, ← Finset.sum_add_distrib] at h
  have hs (i : Fin N) :
      (Finset.univ.filter (fun j => spokeHit c target choice take (i,j))).card +
      (Finset.univ.filter (fun j => leafHit c target choice take (i,j))).card =
      max (picked c target choice i) (2*pickedSpoke c target choice i) := by
    by_cases ht : picked c target choice i ≤ 2*pickedSpoke c target choice i
    · have ht' : take i = true := decide_eq_true ht
      rw [max_eq_right ht]
      simp only [spokeHit, leafHit, ht', true_and, true_implies, pickedSpoke]
      rw [show (Finset.univ.filter (fun j : Fin k => oneHit c target choice (i,j) ∧ c (.inl (i,j)) = target)) =
          (Finset.univ.filter (fun j : Fin k => c (.inl (i,j)) = target ∧ oneHit c target choice (i,j))) by
        ext j; simp [and_comm]]
      omega
    · have ht' : take i = false := decide_eq_false ht
      rw [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge ht))]
      simp [spokeHit,leafHit,ht',picked]
  simpa only [hs,c] using h

end StarGroups
