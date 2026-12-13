import VerifiedTalmud.Catalog

namespace Talmud.TransitionalHoney
open Catalog

/- SOURCE: Shabbat 43b:4.
MODELING: Ashi reads the sun and rain as weather conditions in a transitional month with honey. Test seasonal availability at different times, without requiring simultaneous sun and rain. -/

def accounts (p : Person) (sun : Prop) (rain : Prop) (honey : Prop) := p=«rav-ashi» ∧ (sun ∧ rain ∧ honey)

theorem criterion (sun : Prop) (rain : Prop) (honey : Prop) : accounts «rav-ashi» sun rain True ∧ ¬accounts «rav-ashi» sun rain honey ↔ sun ∧ rain ∧ ¬honey := by
  unfold accounts at *
  grind

theorem consequence (sun : Prop) (rain : Prop) (honey : Prop) (h : honey) : ¬accounts «rav-ashi» sun rain honey ↔ ¬sun ∨ ¬rain := by
  unfold accounts at *
  grind

end Talmud.TransitionalHoney
