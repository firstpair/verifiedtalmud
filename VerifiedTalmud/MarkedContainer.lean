import VerifiedTalmud.Catalog

namespace Talmud.MarkedContainer
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 8:3:4.
MODELING: Use the two and three repetitions in Abba bar Mamal's reported case. Treat other counts as outside the examples, without inferring permission. Test the minimum extension persistent under future repetitions. -/

def listed (p : Person) (marks : Nat) := p=«rebbi-abba-b-rebbi-mamal» ∧ (marks=2 ∨ marks=3)

def persistent (marks : Nat) := 2≤marks

theorem smallestPersistentExtension (bar : Nat → Prop) (n : Nat) : (∀ k, listed «rebbi-abba-b-rebbi-mamal» k → bar k) → (∀ i j, i≤j → bar i → bar j) → persistent n → bar n := by
  intro h grow hn
  exact grow 2 n hn (h 2 ⟨rfl, Or.inl rfl⟩)

theorem beyondTheLiteralExamples (marks : Nat) (added : Nat) : listed «rebbi-abba-b-rebbi-mamal» marks → (persistent (marks+added) ∧ ¬listed «rebbi-abba-b-rebbi-mamal» (marks+added) ↔ 3<marks+added) := by
  unfold listed persistent at *
  grind

end Talmud.MarkedContainer
