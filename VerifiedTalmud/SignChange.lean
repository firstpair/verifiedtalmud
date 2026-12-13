import VerifiedTalmud.Catalog

namespace Talmud.SignChange
open Catalog

/- SOURCE: Bava Batra 155a:4.
MODELING: Isolate Akiva’s evidentiary objection. Allow a binary sign either to persist or change after death. Do not assume any particular age or determine the sale. -/

def compatible (p : Person) (before after change : Prop) := p=Person.akiva ∧ (¬change → (before ↔ after))

theorem uncertain (a : Prop) : compatible Person.akiva True a True ∧ compatible Person.akiva False a True := by
  unfold compatible at *
  grind

theorem boundary (a c : Prop) : compatible Person.akiva True a c ∧ compatible Person.akiva False a c ↔ c := by
  unfold compatible at *
  grind

end Talmud.SignChange
