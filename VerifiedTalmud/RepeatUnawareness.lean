import VerifiedTalmud.Catalog

namespace Talmud.RepeatUnawareness
open Catalog

/- SOURCE: Keritot 17a:20–22.
MODELING: Use the alternative account of Akiva’s question, not an identification of the variant respondent אלעזר. One lapse of awareness covers one or more occurrences. Do not assume the proposed analogy succeeds. -/

def options (p : Person) (occurrences : Nat) (total : Nat) := p=Person.akiva ∧ 1≤occurrences ∧ (total=1 ∨ total=occurrences)

theorem evidenceForSeparation (occurrences : Nat) (total : Nat) : options Person.akiva occurrences total → 1<total → total=occurrences := by
  unfold options at *
  grind

theorem whenOneDecides (occurrences : Nat) (total : Nat) : options Person.akiva occurrences total → total=1 → (total≠occurrences ↔ 2≤occurrences) := by
  unfold options at *
  grind

end Talmud.RepeatUnawareness
