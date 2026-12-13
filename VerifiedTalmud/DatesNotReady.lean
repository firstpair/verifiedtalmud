import VerifiedTalmud.Catalog

namespace Talmud.DatesNotReady
open Catalog

/- SOURCE: Bava Metzia 89a:7–8.
MODELING: Pappa reconciles the two laborer rulings by incomplete ripening. Treat completed sorting and ripening as jointly completing work in this example. -/

def datesNotReady (p : Person) (sorted : Prop) (ripe : Prop) := p=«rav-pappa» ∧ (¬(sorted ∧ ripe))

theorem criterion (sorted : Prop) : datesNotReady «rav-pappa» sorted False ∧ ¬datesNotReady «rav-pappa» sorted True ↔ sorted := by
  unfold datesNotReady at *
  grind

theorem consequence (sorted : Prop) : datesNotReady «rav-pappa» sorted True ↔ ¬sorted := by
  unfold datesNotReady at *
  grind

end Talmud.DatesNotReady
