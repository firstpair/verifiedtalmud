import VerifiedTalmud.Catalog

namespace Talmud.LexicalAmbiguity
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:1:32.
MODELING: Use Levi’s Roman usage of sekhvi as evidence for reading Job. Uniform means the term has the same referent in the verse and the regional usage. Do not assume this lexical bridge without argument. -/

def evidence (p : Person) (localSense : Prop) (verseSense : Prop) (uniform : Prop) := p=«rabbi-levi» ∧ localSense ∧ (uniform → (localSense ↔ verseSense))

theorem transferCondition (localSense : Prop) (verseSense : Prop) (uniform : Prop) : evidence «rabbi-levi» localSense verseSense uniform → ¬verseSense → ¬uniform := by
  unfold evidence at *
  grind

theorem alternativeReadings  : evidence «rabbi-levi» True False False ∧ evidence «rabbi-levi» True True False ∧ ¬evidence «rabbi-levi» True False True := by
  unfold evidence at *
  grind

end Talmud.LexicalAmbiguity
