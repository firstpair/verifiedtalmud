import VerifiedTalmud.Catalog

namespace Talmud.RockPrecedent
open Catalog

/- SOURCE: Zevachim 108b:16–17.
MODELING: Consider Yohanan’s proposed rationale for Shimon from Manoah. Norm means the rock instance was a valid example. The anonymous opposing account allows a temporary exception to a putative altar requirement. -/

def argument (a b : Person) (n t r : Prop) := a=«rabbi-yochanan-b-napacha» ∧ b=«shimon-bar-yochai» ∧ n ∧ (r → t)

theorem exceptionRequired (norm : Prop) (adHoc : Prop) (required : Prop) : argument «rabbi-yochanan-b-napacha» «shimon-bar-yochai» norm adHoc required → required → norm ∧ adHoc := by
  unfold argument at *
  grind

theorem limitsOfPrecedent  : argument «rabbi-yochanan-b-napacha» «shimon-bar-yochai» True True True ∧ argument «rabbi-yochanan-b-napacha» «shimon-bar-yochai» True True False ∧ ¬argument «rabbi-yochanan-b-napacha» «shimon-bar-yochai» True False True := by
  unfold argument at *
  grind

end Talmud.RockPrecedent
