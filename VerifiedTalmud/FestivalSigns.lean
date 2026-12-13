import VerifiedTalmud.Catalog

namespace Talmud.FestivalSigns
open Catalog

/- SOURCE: Bava Batra 147a:16.
MODELING: Abba Shaul’s favorable sign as a one-way prediction. Zevid’s temperature alternatives in a binary warm or cold scenario. Not claims about observed weather. -/

def sign (p : Person) (clear : Prop) (good : Prop) := p=«abba-shaul» ∧ (clear → good)

def forecast (warm : Prop) (yearWarm : Prop) := (warm ↔ yearWarm)

theorem independentSigns (clear : Prop) (good : Prop) (warm : Prop) (yearWarm : Prop) : clear → ¬warm → (sign «abba-shaul» clear good ∧ forecast warm yearWarm ↔ good ∧ ¬yearWarm) := by
  unfold sign forecast at *
  grind

theorem noConverse (warm : Prop) (yearWarm : Prop) : forecast warm yearWarm → sign «abba-shaul» False True ∧ sign «abba-shaul» True True := by
  unfold sign forecast at *
  grind

end Talmud.FestivalSigns
