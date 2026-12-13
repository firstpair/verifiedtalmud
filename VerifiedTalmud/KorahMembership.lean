import VerifiedTalmud.Catalog

namespace Talmud.KorahMembership
open Catalog

/- SOURCE: Sanhedrin 110a:13–14.
MODELING: Compare Yohanan's exclusions with the baraita's inclusions. No alternative cause from the translation is supplied. -/

def excluded (a subject : Person) (s b : Prop) := a=«rabbi-yochanan-b-napacha» ∧ subject=«korach» ∧ ¬s ∧ ¬b

def included (p : Person) (swallowed : Prop) (burned : Prop) := p=«korach» ∧ swallowed ∧ burned

theorem unexpectedAgreement (swallowed : Prop) (burned : Prop) : excluded «rabbi-yochanan-b-napacha» «korach» swallowed burned ∨ included «korach» swallowed burned ↔ (swallowed ↔ burned) := by
  unfold excluded included at *
  grind

theorem singleObservation (swallowed : Prop) (burned : Prop) : excluded «rabbi-yochanan-b-napacha» «korach» swallowed burned ∨ included «korach» swallowed burned → (swallowed ∨ burned) → included «korach» swallowed burned ∧ ¬excluded «rabbi-yochanan-b-napacha» «korach» swallowed burned := by
  unfold excluded included at *
  grind

end Talmud.KorahMembership
