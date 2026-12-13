import VerifiedTalmud.Catalog

namespace Talmud.TastingInference
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:2:3.
MODELING: Abba’s response raises selection of samples. Compare the quality of the tasted sample with that of the sample used. No practical treatment conclusions. -/

def selection (p : Person) (good : Prop) (tasted : Prop) := p=«rabbi-abba» ∧ (tasted → good)

def uniformity (good : Prop) (usedGood : Prop) := good → usedGood

theorem transferPremise (good : Prop) (tasted : Prop) (usedGood : Prop) : selection «rabbi-abba» good tasted → tasted → uniformity good usedGood → usedGood := by
  unfold selection uniformity at *
  grind

theorem exactGap (good : Prop) (tasted : Prop) (usedGood : Prop) : selection «rabbi-abba» good tasted → tasted → (¬usedGood ↔ ¬uniformity good usedGood) := by
  unfold selection uniformity at *
  grind

end Talmud.TastingInference
