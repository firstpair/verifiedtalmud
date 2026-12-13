import VerifiedTalmud.Catalog

namespace Talmud.CityPrayerReports
open Catalog

/- SOURCE: Berakhot 60a:21–22.
MODELING: Mattana’s two reports. The possible lack of defense is rationale for extending prayer, not an extra trigger. -/

def applies (p : Person) (courts : Prop) (second : Prop) := p=«rav-matenah» ∧ (¬courts ∨ second)

theorem detectVariant (courts : Prop) : applies «rav-matenah» courts True ∧ ¬applies «rav-matenah» courts False ↔ courts := by
  unfold applies at *
  grind

theorem institutionAndDefense (courts : Prop) (advocate : Prop) : courts → ¬advocate → applies «rav-matenah» courts True ∧ ¬(courts → advocate) := by
  unfold applies at *
  grind

end Talmud.CityPrayerReports
