import VerifiedTalmud.Catalog

namespace Talmud.PrayerAssistance
open Catalog

/- SOURCE: Sanhedrin 95a:12–14.
MODELING: In Rav's reading of Abishai's help, compare a prayer offered in aid with a proposal relying on the petitioner alone. Treat such assistance as necessary here, not always sufficient. -/

def aid (p : Person) (assisted : Prop) (selfAlone : Prop) (help : Prop) (prayer : Prop) := p=«avishai» ∧ (help → prayer) ∧ (assisted → help) ∧ (selfAlone → ¬help)

theorem noSolitaryExplanation (assisted : Prop) (selfAlone : Prop) (help : Prop) (prayer : Prop) : aid «avishai» assisted selfAlone help prayer → assisted → prayer ∧ ¬selfAlone := by
  unfold aid at *
  grind

theorem limitOfTheReading (assisted : Prop) (selfAlone : Prop) : aid «avishai» assisted selfAlone False True ↔ ¬assisted := by
  unfold aid at *
  grind

end Talmud.PrayerAssistance
