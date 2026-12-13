import VerifiedTalmud.Catalog

namespace Talmud.AlternativePronouncement
open Catalog

/- SOURCE: Nazir 33a:1.
MODELING: Abaye adds an alternative nazirite undertaking to the original condition about the approaching person. The second clause applies under the negation of the first condition. -/

def alternativePronouncement (p : Person) (identified : Prop) (first : Prop) (alternative : Prop) := p=abaye ∧ ((identified ∧ first) ∨ (¬identified ∧ alternative))

theorem criterion (first : Prop) (alternative : Prop) : alternativePronouncement abaye True first alternative ∧ alternativePronouncement abaye False first alternative ↔ first ∧ alternative := by
  unfold alternativePronouncement at *
  grind

theorem consequence (identified : Prop) : alternativePronouncement abaye identified True True ∧ (¬identified → alternativePronouncement abaye identified False True) := by
  unfold alternativePronouncement at *
  grind

end Talmud.AlternativePronouncement
