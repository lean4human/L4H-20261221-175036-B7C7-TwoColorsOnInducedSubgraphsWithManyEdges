import Target
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace StarGroups

abbrev Vertex (N k h : ℕ) := Fin N ⊕ ((Fin N × Fin k) ⊕ (Fin k × Fin h))
abbrev Label (N k h : ℕ) := (Fin N × Fin k) ⊕ ((Fin N × Fin k) × Fin h)

def center {N k h} (i : Fin N) : Vertex N k h := .inl i
def leaf {N k h} (i : Fin N) (j : Fin k) : Vertex N k h := .inr (.inl (i,j))
def external {N k h} (j : Fin k) (u : Fin h) : Vertex N k h := .inr (.inr (j,u))

def ends {N k h} : Label N k h → Vertex N k h × Vertex N k h
  | .inl (i,j) => (center i, leaf i j)
  | .inr ((i,j),u) => (external j u, leaf i j)

theorem ends_injective {N k h} : Function.Injective (@ends N k h) := by
  intro a b eq
  cases a with
  | inl x =>
    cases b with
    | inl y => rcases x with ⟨i,j⟩; rcases y with ⟨a,b⟩
               simp_all [ends, center, leaf]
    | inr y => rcases x with ⟨i,j⟩; rcases y with ⟨⟨a,b⟩,u⟩
               simp [ends, center, external] at eq
  | inr x =>
    cases b with
    | inl y => rcases x with ⟨⟨i,j⟩,u⟩; rcases y with ⟨a,b⟩
               simp [ends, center, external] at eq
    | inr y => rcases x with ⟨⟨i,j⟩,u⟩; rcases y with ⟨⟨a,b⟩,v⟩
               simp_all [ends, external, leaf]

def isLeaf {N k h} : Vertex N k h → Bool
  | .inr (.inl _) => true
  | _ => false

theorem ends_partition {N k h} (e : Label N k h) :
    isLeaf (ends e).1 = false ∧ isLeaf (ends e).2 = true := by
  rcases e with ⟨i,j⟩ | ⟨⟨i,j⟩,u⟩ <;> exact ⟨rfl,rfl⟩

theorem ends_ne {N k h} (e : Label N k h) : (ends e).1 ≠ (ends e).2 := by
  intro he
  have h := congrArg isLeaf he
  rw [(ends_partition e).1, (ends_partition e).2] at h
  contradiction

theorem card_vertex (N k h : ℕ) :
    Fintype.card (Vertex N k h) = N*(k+1)+k*h := by
  simp [Vertex, Nat.mul_add, Nat.add_assoc, Nat.add_comm]

end StarGroups
