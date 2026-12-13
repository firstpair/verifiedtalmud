import VerifiedTalmud.Catalog

namespace Talmud.SealedDeposit
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:3:17.
MODELING: Preserve anonymity of the two positions on benefit while both forbid drinking. The variable drinking selects the proposed use. -/

def answers (drinkAllowed : Prop) := ¬drinkAllowed

def permitted (drinking : Prop) (benefitAllowed : Prop) (drinkAllowed : Prop) := (drinking ∧ drinkAllowed) ∨ (¬drinking ∧ benefitAllowed)

theorem discriminatingInquiry (drinking : Prop) (drinkAllowed : Prop) : answers drinkAllowed → (¬(permitted drinking True drinkAllowed ↔ permitted drinking False drinkAllowed) ↔ ¬drinking) := by
  unfold answers permitted at *
  grind

theorem positiveAnswer (drinking : Prop) (benefitAllowed : Prop) (drinkAllowed : Prop) : answers drinkAllowed → (permitted drinking benefitAllowed drinkAllowed ↔ ¬drinking ∧ benefitAllowed) := by
  unfold answers permitted at *
  grind

end Talmud.SealedDeposit
