import VerifiedTalmud.Catalog

namespace Talmud.MorningFirmament
open Catalog

/- SOURCE: Berakhot 59a:14–15.
MODELING: Treat Abaye's overnight rain and clearing morning wind as sufficient for purity. Contrast the report from Hisda about the period after the destruction. Theological descriptions only. -/

def weather (p : Person) (rain : Prop) (wind : Prop) (clearSky : Prop) := p=abaye ∧ (rain ∧ wind → clearSky)

def period (p : Person) (later : Prop) (clearSky : Prop) := p=«rav-chisda» ∧ (later → ¬clearSky)

theorem incompatibilityWindow (rain : Prop) (wind : Prop) (later : Prop) (clearSky : Prop) : weather abaye rain wind clearSky → period «rav-chisda» later clearSky → later → ¬rain ∨ ¬wind := by
  unfold weather period at *
  grind

theorem existenceOfAReading (rain : Prop) (wind : Prop) (later : Prop) : (∃ pureSky, weather abaye rain wind pureSky ∧ period «rav-chisda» later pureSky) ↔ ¬(rain ∧ wind ∧ later) := by
  unfold weather period
  constructor
  · rintro ⟨sky,h,k⟩
    grind
  · intro h
    exact ⟨rain ∧ wind, by grind⟩

end Talmud.MorningFirmament
