import VerifiedTalmud.Catalog

namespace Talmud.ObligationExceptions
open Catalog

/- SOURCE: Eruvin 27a:4–6.
MODELING: Use the matza and study counterexamples to Johanan’s two rejected universal readings. The flags for the two commandments denote obligations on women. -/

def examples (p : Person) (matza : Prop) (study : Prop) := p=«rabbi-yochanan-b-napacha» ∧ matza ∧ ¬study

def applyRules (matza : Prop) (study : Prop) (allTimedExempt : Prop) (allOthersDue : Prop) := (allTimedExempt → ¬matza) ∧ (allOthersDue → study)

theorem independentFailures (matza : Prop) (study : Prop) (allTimedExempt : Prop) (allOthersDue : Prop) : examples «rabbi-yochanan-b-napacha» matza study → applyRules matza study allTimedExempt allOthersDue → ¬allTimedExempt ∧ ¬allOthersDue := by
  unfold examples applyRules at *
  grind

theorem converseGap (matza : Prop) (study : Prop) (allTimedExempt : Prop) (allOthersDue : Prop) : ¬allTimedExempt → ¬allOthersDue → ¬matza → study → applyRules matza study allTimedExempt allOthersDue ∧ ¬examples «rabbi-yochanan-b-napacha» matza study := by
  unfold examples applyRules at *
  grind

end Talmud.ObligationExceptions
