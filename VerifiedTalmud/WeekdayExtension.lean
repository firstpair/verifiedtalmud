import VerifiedTalmud.Catalog

namespace Talmud.WeekdayExtension
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 9:3:5.
MODELING: Yohanan’s reported transfer of weekday practice. Compare a reading excepting day three with one that includes it, without giving treatment instructions. -/

def inclusive (p : Person) (weekday : Prop) (sabbath : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (weekday → sabbath)

def limited (weekday : Prop) (third : Prop) (sabbath : Prop) := weekday → ¬third → sabbath

theorem exceptionalGap (weekday : Prop) (third : Prop) (sabbath : Prop) : limited weekday third sabbath ∧ ¬inclusive «rabbi-yochanan-b-napacha» weekday sabbath ↔ weekday ∧ third ∧ ¬sabbath := by
  unfold inclusive limited at *
  grind

theorem transferDirection (weekday : Prop) (sabbath : Prop) : inclusive «rabbi-yochanan-b-napacha» weekday sabbath → ¬sabbath → ¬weekday := by
  unfold inclusive at *
  grind

end Talmud.WeekdayExtension
