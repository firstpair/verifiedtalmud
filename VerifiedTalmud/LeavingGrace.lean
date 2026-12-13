import VerifiedTalmud.Catalog

namespace Talmud.LeavingGrace
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 7:1:5.
MODELING: Compare the two readings of first blessing for a departing member of three. Count completion of the feeding blessing in sequence after invitation. Distinguish Rav’s school from Rav. -/

def academy (invited : Prop) := invited

def secondReading (p : Person) (invited : Prop) (fedBlessing : Prop) := p=«rav-zera» ∧ invited ∧ fedBlessing

theorem departureGap (invited : Prop) (fedBlessing : Prop) : academy invited ∧ ¬secondReading «rav-zera» invited fedBlessing ↔ invited ∧ ¬fedBlessing := by
  unfold academy secondReading at *
  grind

theorem afterCompletion (invited : Prop) (fedBlessing : Prop) : fedBlessing → (academy invited ↔ secondReading «rav-zera» invited fedBlessing) := by
  unfold academy secondReading at *
  grind

end Talmud.LeavingGrace
