import VerifiedTalmud.Catalog

namespace Talmud.FestivalPostponements
open Catalog

/- SOURCE: Megillah 5a:12–15.
MODELING: Use Rav Oshaya's reading associated here with Beit Shammai. Use the unqualified Rav Hoshaya register key for the reading רב אושעיא, without a generation claim. Track only the calendar reasons given for postponement. Festival and Sabbath may coincide. -/

def allocation (p : Person) (sabbath : Prop) (festival : Prop) (peaceDelay : Prop) (appearanceDelay : Prop) := p=«rav-hoshaya» ∧ (peaceDelay ↔ sabbath) ∧ (appearanceDelay ↔ sabbath ∨ festival)

theorem differentSchedules (sabbath : Prop) (festival : Prop) (peaceDelay : Prop) (appearanceDelay : Prop) : allocation «rav-hoshaya» sabbath festival peaceDelay appearanceDelay → (¬(peaceDelay ↔ appearanceDelay) ↔ festival ∧ ¬sabbath) := by
  unfold allocation at *
  grind

theorem noReverseOrder (sabbath : Prop) (festival : Prop) (peaceDelay : Prop) (appearanceDelay : Prop) : allocation «rav-hoshaya» sabbath festival peaceDelay appearanceDelay → (peaceDelay → appearanceDelay) ∧ (¬appearanceDelay → ¬sabbath ∧ ¬festival) := by
  unfold allocation at *
  grind

end Talmud.FestivalPostponements
