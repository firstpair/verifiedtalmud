import VerifiedTalmud.Catalog

namespace Talmud.RabbinicReading
open Catalog

/- SOURCE: Nazir 58b:12.
MODELING: Reconcile Yohanan's liability language with the objection limiting the rule to scribal law. Test the proposed two-source reading only. -/

def rabbinicReading (p : Person) (biblical : Prop) (rabbinic : Prop) (liable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((liable ↔ biblical ∨ rabbinic) ∧ ¬biblical)

theorem criterion (biblical : Prop) (rabbinic : Prop) (liable : Prop) (h : rabbinicReading «rabbi-yochanan-b-napacha» biblical rabbinic liable) (l : liable) : rabbinic := by
  unfold rabbinicReading at *
  grind

theorem consequence (rabbinic : Prop) : rabbinicReading «rabbi-yochanan-b-napacha» False rabbinic False ↔ ¬rabbinic := by
  unfold rabbinicReading at *
  grind

end Talmud.RabbinicReading
