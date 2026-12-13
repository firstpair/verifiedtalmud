import VerifiedTalmud.Catalog

namespace Talmud.WineAlternatives
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:11:3.
MODELING: Test the stated dichotomy of permitting drinking or forbidding all benefit. Assume that permission to drink entails permission to benefit. Compare Abbahu's reported positive decision. -/

def choice (drink : Prop) (benefit : Prop) := drink ∨ ¬benefit

def order (drink : Prop) (benefit : Prop) := drink → benefit

def ruling (p : Person) (drink : Prop) := p=«rabbi-abahu» ∧ drink

theorem excludedIntermediateVerdict (drink : Prop) (benefit : Prop) : choice drink benefit ∧ order drink benefit ↔ (drink ↔ benefit) := by
  unfold choice order at *
  grind

theorem recoveringTheReport (drink : Prop) (benefit : Prop) : choice drink benefit → order drink benefit → (ruling «rabbi-abahu» drink ↔ benefit) := by
  unfold choice order ruling at *
  grind

end Talmud.WineAlternatives
