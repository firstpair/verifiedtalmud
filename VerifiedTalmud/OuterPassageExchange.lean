import VerifiedTalmud.Catalog

namespace Talmud.OuterPassageExchange
open Catalog
set_option autoImplicit false

def fits (p : Person) (e s : Prop) := p=«rava» ∧ (e ∧ s)

theorem gap (e s : Prop) : (e ∧ ¬fits «rava» e s) ↔ e ∧ ¬s := by
  unfold fits at *
  grind

theorem cases : ¬fits «rava» False True ∧ ¬fits «rava» True False ∧ fits «rava» True True := by
  unfold fits at *
  grind

end Talmud.OuterPassageExchange
