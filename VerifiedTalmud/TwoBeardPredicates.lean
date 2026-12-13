import VerifiedTalmud.Catalog

namespace Talmud.TwoBeardPredicates
open Catalog

/- SOURCE: Makkot 21a:6–7.
MODELING: Test the anonymous paired verse derivation for a single act. No assignment of that derivation to the preceding individual opinion. -/

def joint (shave : Prop) (destroy : Prop) := shave ∧ destroy

theorem overextension (shave : Prop) (destroy : Prop) : (shave ∨ destroy) ∧ ¬joint shave destroy ↔ (shave ↔ ¬destroy) := by
  unfold joint at *
  grind

theorem independentNecessity  : ¬joint True False ∧ ¬joint False True ∧ joint True True := by
  unfold joint at *
  grind

end Talmud.TwoBeardPredicates
