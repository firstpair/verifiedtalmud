import VerifiedTalmud.Catalog

namespace Talmud.ProspectiveGuests
open Catalog

/- SOURCE: Pesachim 48a:8–11.
MODELING: Test two alternative restrictions on Rami's transfer of the disagreement. Pappa suggests requiring individual suitability for the baker. The second reply allows suitability for guests absent an inevitably unusable portion. Neither alternative is imposed as a ruling. -/

def pappa (p : Person) (selfFit : Prop) := p=«rav-pappa» ∧ selfFit

def secondReply (selfFit : Prop) (guestFit : Prop) (unusable : Prop) := (selfFit ∨ guestFit) ∧ ¬unusable

theorem guestsAlone (selfFit : Prop) (guestFit : Prop) (unusable : Prop) : secondReply selfFit guestFit unusable ∧ ¬pappa «rav-pappa» selfFit ↔ ¬selfFit ∧ guestFit ∧ ¬unusable := by
  unfold pappa secondReply at *
  grind

theorem individuallyVersusCollectively (selfFit : Prop) (guestFit : Prop) (unusable : Prop) : pappa «rav-pappa» selfFit ∧ ¬secondReply selfFit guestFit unusable ↔ selfFit ∧ unusable := by
  unfold pappa secondReply at *
  grind

end Talmud.ProspectiveGuests
