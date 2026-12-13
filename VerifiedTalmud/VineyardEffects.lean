import VerifiedTalmud.Catalog

namespace Talmud.VineyardEffects
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 7:2:6.
MODELING: For the disputed interior impose each reported pair of effects only in that zone. No rule assumed outside. -/

def john (p : Person) (between : Prop) (barred : Prop) (sanctified : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (between → barred ∧ sanctified)

def lakish (p : Person) (between : Prop) (barred : Prop) (sanctified : Prop) := p=«rabbi-shimon-b-lakish» ∧ (between → barred ∧ ¬sanctified)

theorem compatibleReports (between : Prop) (barred : Prop) (sanctified : Prop) : john «rabbi-yochanan-b-napacha» between barred sanctified ∧ lakish «rabbi-shimon-b-lakish» between barred sanctified ↔ ¬between := by
  unfold john lakish at *
  grind

theorem sharedRestriction (between : Prop) (barred : Prop) (sanctified : Prop) : between → (john «rabbi-yochanan-b-napacha» between barred sanctified ∨ lakish «rabbi-shimon-b-lakish» between barred sanctified ↔ barred) := by
  unfold john lakish at *
  grind

end Talmud.VineyardEffects
