import VerifiedTalmud.Catalog

namespace Talmud.ContractReversal
open Catalog

/- SOURCE: Ketubot 10a:3–6.
MODELING: The reports attach opposite origins to Rabban Shimon ben Gamliel. A reversal toggles that report. Test the independent support from Cappadocian currency for a Torah basis. -/

def reports (p : Person) (flipFirst : Prop) (flipSecond : Prop) (scriptural : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (scriptural ↔ ¬flipFirst) ∧ (scriptural ↔ flipSecond)

theorem singleCorrection (flipFirst : Prop) (flipSecond : Prop) (scriptural : Prop) : reports «rabban-shimon-b-gamliel-(ii)» flipFirst flipSecond scriptural → ¬(flipFirst ↔ flipSecond) := by
  unfold reports at *
  grind

theorem discriminatingEvidence (flipFirst : Prop) (flipSecond : Prop) (scriptural : Prop) : reports «rabban-shimon-b-gamliel-(ii)» flipFirst flipSecond scriptural → (scriptural ↔ ¬flipFirst ∧ flipSecond) := by
  unfold reports at *
  grind

end Talmud.ContractReversal
