import VerifiedTalmud.Catalog

namespace Talmud.RetractionHorn
open Catalog
set_option autoImplicit false

def fulfilled (p : Person) (b r : Prop) := p=«rav-yehudah-b-yechezkel» ∧ b ∨ p=«rava» ∧ r

theorem difference (b r : Prop) : ¬(fulfilled «rav-yehudah-b-yechezkel» b r ↔ fulfilled «rava» b r) ↔ ¬(b ↔ r) := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rava» := by decide
  unfold fulfilled at *
  grind

theorem stable (p : Person) (r : Prop) (x : fulfilled p True r ∨ fulfilled p False r) : (fulfilled p True r ↔ fulfilled p False r) ↔ p=«rava» := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rava» := by decide
  unfold fulfilled at *
  grind

end Talmud.RetractionHorn
