import VerifiedTalmud.Catalog

namespace Talmud.SingleLapseCount
open Catalog

/- SOURCE: Keritot 15b:9.
MODELING: Generalize Akiva's question about five acts within one lapse to a positive count. Preserve both alternatives and the lack of a reported decision. -/

def choices (p : Person) (count : Nat) (liability : Nat) := p=Person.akiva ∧ (liability=count ∨ liability=1)

theorem whenAnswersDiverge (count : Nat) (liability : Nat) : choices Person.akiva count liability → 1<count → (1<liability ↔ liability=count) := by
  unfold choices at *
  grind

theorem noIntermediateVerdict (count : Nat) (liability : Nat) : choices Person.akiva count liability → 1<liability → ¬liability<count := by
  unfold choices at *
  grind

end Talmud.SingleLapseCount
