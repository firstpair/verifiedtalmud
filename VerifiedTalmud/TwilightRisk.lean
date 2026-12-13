import VerifiedTalmud.Catalog

namespace Talmud.TwilightRisk
open Catalog

/- SOURCE: Pesachim 54b:12–13.
MODELING: Pappa’s strict twilight reading and the borrowed distinction of Shesha bar Rav Idi concerning calendar doubt. An objection arises if the leniency is read as covering twilight. Track strictness in each of the two isolated cases. -/

def compatible (speaker gloss : Person) (twilight calendar : Prop) := speaker=«rav-pappa» ∧ gloss=«rav-shesha-b-rav-idi» ∧ twilight ∧ ¬calendar

theorem uniform (s : Prop) : ¬compatible «rav-pappa» «rav-shesha-b-rav-idi» s s := by
  unfold compatible at *
  grind

theorem transfer (t c : Prop) (h : t → c) : ¬compatible «rav-pappa» «rav-shesha-b-rav-idi» t c := by
  unfold compatible at *
  grind

end Talmud.TwilightRisk
