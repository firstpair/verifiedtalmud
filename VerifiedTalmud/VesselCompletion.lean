import VerifiedTalmud.Catalog

namespace Talmud.VesselCompletion
open Catalog

/- SOURCE: Zevachim 34a:7–9.
MODELING: Read Rava's linkage as requiring completion for the prohibition here. A vessel supplies effective completion in the wood and frankincense answer. -/

def conditionRule (p : Person) (complete : Prop) (barred : Prop) := p=rava ∧ (barred → complete)

def completion (vessel : Prop) (complete : Prop) := vessel → complete

theorem compatibility (vessel : Prop) (complete : Prop) (barred : Prop) : completion vessel complete → vessel → conditionRule rava complete barred := by
  unfold conditionRule completion at *
  grind

theorem effectiveLimit (vessel : Prop) (complete : Prop) (barred : Prop) : completion vessel complete → conditionRule rava complete barred → ¬complete → ¬vessel ∧ ¬barred := by
  unfold conditionRule completion at *
  grind

end Talmud.VesselCompletion
