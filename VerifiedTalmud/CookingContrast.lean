import VerifiedTalmud.Catalog

namespace Talmud.CookingContrast
open Catalog
set_option autoImplicit false

def eat (p : Person) (i a w : Prop) := ¬i ∧ (p=«rabbi-meir» ∨ p=«rabbi-yohanan-hasandlar» ∧ a ∧ ¬w)

theorem range (i a w : Prop) : (eat «rabbi-meir» i a w ∧ ¬eat «rabbi-yohanan-hasandlar» i a w) ↔ ¬i ∧ (¬a ∨ w) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yohanan-hasandlar» := by decide
  unfold eat at *
  grind

theorem shared (i a w : Prop) : (eat «rabbi-meir» i a w ∧ eat «rabbi-yohanan-hasandlar» i a w) ↔ ¬i ∧ a ∧ ¬w := by
  have distinct : «rabbi-meir» ≠ «rabbi-yohanan-hasandlar» := by decide
  unfold eat at *
  grind

end Talmud.CookingContrast
