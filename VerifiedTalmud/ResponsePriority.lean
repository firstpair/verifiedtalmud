import VerifiedTalmud.Catalog

namespace Talmud.ResponsePriority
open Catalog

/- SOURCE: Sotah 48a:19.
MODELING: Yosef’s ranking as explained for a choice between two simultaneous practices when only one can be stopped. No generalization beyond the reported comparison. -/

def first (p : Person) (womenLead : Prop) := p=«rav-yosef-b-chiyya» ∧ womenLead

def also (p : Person) (menLead : Prop) (womenLead : Prop) (canStopBoth : Prop) := p=«rav-yosef-b-chiyya» ∧ menLead ∧ (¬womenLead ∨ canStopBoth)

theorem constrainedChoice (menLead : Prop) (womenLead : Prop) (canStopBoth : Prop) : menLead → womenLead → ¬canStopBoth → first «rav-yosef-b-chiyya» womenLead ∧ ¬also «rav-yosef-b-chiyya» menLead womenLead canStopBoth := by
  unfold first also at *
  grind

theorem jointAction (menLead : Prop) (womenLead : Prop) (canStopBoth : Prop) : first «rav-yosef-b-chiyya» womenLead ∧ also «rav-yosef-b-chiyya» menLead womenLead canStopBoth ↔ womenLead ∧ menLead ∧ canStopBoth := by
  unfold first also at *
  grind

end Talmud.ResponsePriority
