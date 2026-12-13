import VerifiedTalmud.Catalog

namespace Talmud.CasualTeruma
open Catalog

/- SOURCE: Bava Kamma 114b:20–22.
MODELING: Test whether Rabbi’s grant based on casual speech witnesses reliance under Torah law. The reply limits its force to rabbinic teruma. -/

def evidence (p : Person) (grant : Prop) (torah : Prop) := p=rabi ∧ grant ∧ torah

theorem missingStatus (grant : Prop) (torah : Prop) : grant → (¬evidence rabi grant torah ↔ ¬torah) := by
  unfold evidence at *
  grind

theorem twoScenarios (grant : Prop) : grant → evidence rabi grant True ∧ ¬evidence rabi grant False := by
  unfold evidence at *
  grind

end Talmud.CasualTeruma
