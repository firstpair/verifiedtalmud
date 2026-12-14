import VerifiedTalmud.Catalog

namespace Talmud.DailyCommendation
open Catalog

/- SOURCE: Pesachim 113a:13.
MODELING: Model Yohanan’s three listed kinds only, with quietTithe denoting discreet tithing. No inference about Rav Safra beyond the stated details. -/

def listed (p : Person) (single : Prop) (city : Prop) (abstains : Prop) (poor : Prop) (returns : Prop) (rich : Prop) (quietTithe : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((single ∧ city ∧ abstains) ∨ (poor ∧ returns) ∨ (rich ∧ quietTithe))

theorem cityResident (single : Prop) (city : Prop) (abstains : Prop) (poor : Prop) (returns : Prop) (rich : Prop) (quietTithe : Prop) : single → city → ¬poor → ¬rich → (listed «rabbi-yochanan-b-napacha» single city abstains poor returns rich quietTithe ↔ abstains) := by
  unfold listed at *
  grind

theorem publicTithing (single : Prop) (city : Prop) (abstains : Prop) (poor : Prop) (returns : Prop) (rich : Prop) (quietTithe : Prop) : rich → ¬poor → ¬quietTithe → (listed «rabbi-yochanan-b-napacha» single city abstains poor returns rich quietTithe ↔ single ∧ city ∧ abstains) := by
  unfold listed at *
  grind

end Talmud.DailyCommendation
