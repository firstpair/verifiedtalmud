import VerifiedTalmud.Catalog

namespace Talmud.BeautificationReadings
open Catalog

/- SOURCE: Shabbat 133b:5–6.
MODELING: Contrast the scroll example of aesthetic care with Abba Shaul’s paired ethical exhortation. Craft records the cited fine workmanship, with no assumption linking it to personal conduct. -/

def conduct (p : Person) (kind : Prop) (merciful : Prop) := p=«abba-shaul» ∧ kind ∧ merciful

def both (craft : Prop) (kind : Prop) (merciful : Prop) := craft ∧ kind ∧ merciful

theorem independentDemands (craft : Prop) (kind : Prop) (merciful : Prop) : conduct «abba-shaul» kind merciful ∧ ¬both craft kind merciful ↔ kind ∧ merciful ∧ ¬craft := by
  unfold conduct both at *
  grind

theorem compassionGap (craft : Prop) (kind : Prop) (merciful : Prop) : craft → (¬kind ∨ ¬merciful) → ¬conduct «abba-shaul» kind merciful ∧ ¬both craft kind merciful := by
  unfold conduct both at *
  grind

end Talmud.BeautificationReadings
