import VerifiedTalmud.Catalog

namespace Talmud.ReleasedDebt
open Catalog
set_option autoImplicit false

def benefit (p : Person) (r b : Prop) := p=«rava» ∧ (b → r)

theorem unpaid (r : Prop) : benefit «rava» r False ∧ ¬benefit «rava» r True ↔ ¬r := by
  unfold benefit at *
  grind

theorem limit (r : Prop) : benefit «rava» r False ∧ benefit «rava» r True ↔ r := by
  unfold benefit at *
  grind

end Talmud.ReleasedDebt
