import VerifiedTalmud.Catalog

namespace Talmud.RansomGrounds
open Catalog
set_option autoImplicit false

def redeem (p : Person) (w m : Prop) := p=«abaye» ∧ w ∧ ¬m

theorem divide (w m : Prop) : (redeem «abaye» w m ∧ ¬redeem «rava» w m) ↔ w ∧ ¬m := by
  have d : «abaye» ≠ «rava» := by decide
  unfold redeem
  grind

theorem agreement (w m : Prop) (x : w ↔ ¬m) : (¬redeem «rava» w m ∧ ¬redeem «abaye» w m) ↔ m := by
  have d : «abaye» ≠ «rava» := by decide
  unfold redeem
  grind

end Talmud.RansomGrounds
