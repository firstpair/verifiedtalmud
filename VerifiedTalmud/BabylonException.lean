import VerifiedTalmud.Catalog

namespace Talmud.BabylonException
open Catalog
set_option autoImplicit false

def exception (p : Person) (b n r : Prop) := p=«rav-huna» ∧ (¬n ∨ (b ∧ r))

theorem special (b n r : Prop) : (exception «rav-huna» b n r ∧ n) ↔ n ∧ b ∧ r := by
  unfold exception at *
  grind

theorem arrival (b n : Prop) : (exception «rav-huna» b n True ∧ ¬exception «rav-huna» b n False) ↔ b ∧ n := by
  unfold exception at *
  grind

end Talmud.BabylonException
