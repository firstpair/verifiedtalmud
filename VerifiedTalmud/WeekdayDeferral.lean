import VerifiedTalmud.Catalog

namespace Talmud.WeekdayDeferral
open Catalog

/- SOURCE: Pesachim 83b:11–13.
MODELING: Abaye excludes weekday offerings on either Sabbath or festival. Isolate these calendar impediments, without deciding other requirements. -/

def weekdayDeferral (p : Person) (weekday : Prop) (sabbath : Prop) (festival : Prop) := p=abaye ∧ (weekday ∧ (sabbath ∨ festival))

theorem criterion (weekday : Prop) (festival : Prop) : weekdayDeferral abaye weekday True festival ∧ ¬weekdayDeferral abaye weekday False festival ↔ weekday ∧ ¬festival := by
  unfold weekdayDeferral at *
  grind

theorem consequence (weekday : Prop) (sabbath : Prop) (festival : Prop) : weekdayDeferral abaye weekday sabbath festival ↔ weekdayDeferral abaye weekday festival sabbath := by
  unfold weekdayDeferral at *
  grind

end Talmud.WeekdayDeferral
