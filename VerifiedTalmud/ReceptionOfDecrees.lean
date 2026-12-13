import VerifiedTalmud.Catalog

namespace Talmud.ReceptionOfDecrees
open Catalog

/- SOURCE: Chullin 6a:7.
MODELING: The later decree is jointly attributed to Rabbi Ami and Rabbi Assi. Compare promulgation alone with reception as a second condition of effectiveness. -/

def history (p : Person) (oldIssued : Prop) (newIssued : Prop) (oldAccepted : Prop) (newAccepted : Prop) := p=«rabbi-assi» ∧ oldIssued ∧ newIssued ∧ ¬oldAccepted ∧ newAccepted

def effective (oldIssued : Prop) (oldAccepted : Prop) := oldIssued ∧ oldAccepted

theorem noveltyOfAcceptance (oldIssued : Prop) (newIssued : Prop) (oldAccepted : Prop) (newAccepted : Prop) : history «rabbi-assi» oldIssued newIssued oldAccepted newAccepted → (oldIssued ↔ newIssued) ∧ ¬effective oldIssued oldAccepted ∧ effective newIssued newAccepted := by
  unfold history effective at *
  grind

theorem counterfactualNecessity (oldIssued : Prop) (newIssued : Prop) (oldAccepted : Prop) (newAccepted : Prop) : history «rabbi-assi» oldIssued newIssued oldAccepted newAccepted → (∀ acceptLater : Prop, ¬(effective oldIssued oldAccepted ↔ effective newIssued acceptLater) ↔ acceptLater) := by
  unfold history effective at *
  grind

end Talmud.ReceptionOfDecrees
