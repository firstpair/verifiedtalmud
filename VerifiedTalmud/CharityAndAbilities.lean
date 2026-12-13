import VerifiedTalmud.Catalog

namespace Talmud.CharityAndAbilities
open Catalog

/- SOURCE: Bava Batra 9b:12.
MODELING: Represent Yehoshua ben Levi's homily as three household-level outcomes. These need not describe a single child or exhaust the sources of such gifts. -/

def promise (p : Person) (regular : Prop) (wise : Prop) (wealthy : Prop) (narrative : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (regular → wise ∧ wealthy ∧ narrative)

theorem mixedOutcome (regular : Prop) (wise : Prop) (wealthy : Prop) (narrative : Prop) : promise «rabbi-yehoshua-b-levi» regular wise wealthy narrative → wise → wealthy → ¬narrative → ¬regular := by
  unfold promise at *
  grind

theorem noReverseInference (wise : Prop) (wealthy : Prop) (narrative : Prop) : wise → wealthy → narrative → promise «rabbi-yehoshua-b-levi» True wise wealthy narrative ∧ promise «rabbi-yehoshua-b-levi» False wise wealthy narrative := by
  unfold promise at *
  grind

end Talmud.CharityAndAbilities
