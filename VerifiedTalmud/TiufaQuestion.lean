import VerifiedTalmud.Catalog

namespace Talmud.TiufaQuestion
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:1:2.
MODELING: Tiufa asks whether both conditions may be excluded from the prohibition. The response assumes one inclusion and one exclusion and selects the one needing bodily action. -/

def alternative (p : Person) (bodily : Prop) (mourning : Prop) := p=«the-reddish-rebbi-tiufa» ∧ ¬bodily ∧ ¬mourning

def one (bodily : Prop) (mourning : Prop) := (bodily ∨ mourning) ∧ ¬(bodily ∧ mourning)

theorem blockedReading (bodily : Prop) (mourning : Prop) : one bodily mourning → ¬alternative «the-reddish-rebbi-tiufa» bodily mourning := by
  unfold alternative one at *
  grind

theorem remainingChoice (bodily : Prop) (mourning : Prop) : ¬alternative «the-reddish-rebbi-tiufa» bodily mourning → ¬mourning → bodily := by
  unfold alternative at *
  grind

end Talmud.TiufaQuestion
