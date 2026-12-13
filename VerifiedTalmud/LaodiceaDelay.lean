import VerifiedTalmud.Catalog

namespace Talmud.LaodiceaDelay
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:1:7.
MODELING: Zeira asks which of two reasons explains waiting. Yitzhak bar Nahman specifies the night rule. No resolution of the last question about all converts. -/

def possible (p : Person) (waitNight : Prop) (honor : Prop) (nightBar : Prop) := p=«rav-zera» ∧ (waitNight ↔ honor ∨ nightBar)

def reply (p : Person) (nightBar : Prop) := p=«rabbi-yitzhak-b-nahman» ∧ nightBar

theorem observationAmbiguous (waitNight : Prop) : waitNight → possible «rav-zera» waitNight True False ∧ possible «rav-zera» waitNight False True := by
  unfold possible at *
  grind

theorem robustDelay (waitNight : Prop) (honor : Prop) (nightBar : Prop) : reply «rabbi-yitzhak-b-nahman» nightBar → possible «rav-zera» waitNight honor nightBar → waitNight ∧ possible «rav-zera» waitNight False nightBar := by
  unfold possible reply at *
  grind

end Talmud.LaodiceaDelay
