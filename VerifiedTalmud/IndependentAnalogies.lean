import VerifiedTalmud.Catalog

namespace Talmud.IndependentAnalogies
open Catalog

/- SOURCE: Keritot 5a:14–17.
MODELING: Formalize only dependence on verbal analogy of the two fundamental teachings cited. First and second denote retention of each teaching with its presented derivation. -/

def ab (p : Person) (first : Prop) (analogy : Prop) := p=abaye ∧ (first → analogy)

def ashi (p : Person) (second : Prop) (analogy : Prop) := p=«rav-ashi» ∧ (second → analogy)

theorem eitherExampleSuffices (first : Prop) (second : Prop) (analogy : Prop) : ab abaye first analogy → ashi «rav-ashi» second analogy → (first ∨ second) → analogy := by
  unfold ab ashi at *
  grind

theorem noInferenceBetweenExamples (analogy : Prop) : analogy → ab abaye True analogy ∧ ashi «rav-ashi» False analogy ∧ ab abaye False analogy ∧ ashi «rav-ashi» True analogy := by
  unfold ab ashi at *
  grind

end Talmud.IndependentAnalogies
