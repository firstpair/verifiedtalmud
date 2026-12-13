import VerifiedTalmud.Catalog

namespace Talmud.FixedDutyConsecration
open Catalog

/- SOURCE: Pesachim 66b:3.
MODELING: Test the stated distinction illustrated by Yohanan only for obligations on a Sabbath or festival. Fixed means the obligation has its particular time then. -/

def rule (p : Person) (obligation : Prop) (fixed : Prop) (sabbath : Prop) (festival : Prop) (allowed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (obligation ∧ (sabbath ∨ festival) → (allowed ↔ fixed))

theorem generalProhibitionFails (obligation : Prop) (fixed : Prop) (sabbath : Prop) (festival : Prop) (allowed : Prop) : rule «rabbi-yochanan-b-napacha» obligation fixed sabbath festival allowed → obligation → fixed → ¬allowed → ¬sabbath ∧ ¬festival := by
  unfold rule at *
  grind

theorem daySubstitution (fixed : Prop) (allowed : Prop) : rule «rabbi-yochanan-b-napacha» True fixed True False allowed → ∀ a : Prop, rule «rabbi-yochanan-b-napacha» True fixed False True a → (allowed ↔ a) := by
  unfold rule at *
  grind

end Talmud.FixedDutyConsecration
