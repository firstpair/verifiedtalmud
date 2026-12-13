import VerifiedTalmud.Catalog

namespace Talmud.TribalEstatePassage
open Catalog

/- SOURCE: Bava Batra 109b:3.
MODELING: Read Rabbi's exclusivity claim as requiring a daughter for this kind of intertribal movement. Assume the son's and husband's routes exhaust the modeled paths, without asserting either heir must be from a different tribe. -/

def transfer (p : Person) (daughter : Prop) (sonHeir : Prop) (husbandHeir : Prop) (crossing : Prop) := p=rabi ∧ (crossing → daughter) ∧ (crossing → sonHeir ∨ husbandHeir)

theorem identifyingTheRemainingHeir (daughter : Prop) (sonHeir : Prop) (husbandHeir : Prop) (crossing : Prop) : transfer rabi daughter sonHeir husbandHeir crossing → crossing → ¬sonHeir → daughter ∧ husbandHeir := by
  unfold transfer at *
  grind

theorem routesDoNotCompelAChange (daughter : Prop) (sonHeir : Prop) (husbandHeir : Prop) : transfer rabi daughter sonHeir husbandHeir True ∧ transfer rabi daughter sonHeir husbandHeir False ↔ daughter ∧ (sonHeir ∨ husbandHeir) := by
  unfold transfer at *
  grind

end Talmud.TribalEstatePassage
