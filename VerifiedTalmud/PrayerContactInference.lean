import VerifiedTalmud.Catalog

namespace Talmud.PrayerContactInference
open Catalog

/- SOURCE: Jerusalem Talmud Challah 2:1:18.
MODELING: Use Huna's condition and the explanation that the uncleaned case entails bodily contact. Hold other requirements fixed. -/

def criterion (p : Person) (contact : Prop) (permitted : Prop) := p=«rav-huna» ∧ (permitted ↔ ¬contact)

def explanation (contact : Prop) (uncleaned : Prop) := uncleaned → contact

theorem derivedRestriction (contact : Prop) (uncleaned : Prop) (permitted : Prop) : criterion «rav-huna» contact permitted → explanation contact uncleaned → uncleaned → ¬permitted := by
  unfold criterion explanation at *
  grind

theorem reconstructingTheBridge (contact : Prop) (uncleaned : Prop) (permitted : Prop) : criterion «rav-huna» contact permitted → ((uncleaned → ¬permitted) ↔ explanation contact uncleaned) := by
  unfold criterion explanation at *
  grind

end Talmud.PrayerContactInference
