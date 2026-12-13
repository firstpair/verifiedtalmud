import VerifiedTalmud.Catalog

namespace Talmud.ReceptacleHabit
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 2:1:4.
MODELING: Preserve Eleazar’s payment statement for the nonhabitual branch and the receptacle distinction. Do not infer a payment result for the habitual case. -/

def rule (p : Person) (habitual : Prop) (required : Prop) (full : Prop) := p=«rabbi-elazar-b-pedat» ∧ (habitual ↔ required) ∧ (¬habitual → full)

theorem missingPaymentImplication (habitual : Prop) (required : Prop) (full : Prop) : rule «rabbi-elazar-b-pedat» habitual required full → ¬full → habitual ∧ required := by
  unfold rule at *
  grind

theorem converseGap (habitual : Prop) (required : Prop) : rule «rabbi-elazar-b-pedat» habitual required True ∧ rule «rabbi-elazar-b-pedat» habitual required False ↔ habitual ∧ required := by
  unfold rule at *
  grind

end Talmud.ReceptacleHabit
