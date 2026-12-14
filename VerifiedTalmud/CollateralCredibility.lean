import VerifiedTalmud.Catalog

namespace Talmud.CollateralCredibility
open Catalog
set_option autoImplicit false

def supported (p : Person) (l : Prop) (c v : Nat) := p=«rava» ∧ c≤v ∨ p=«abaye» ∧ ¬l ∧ c≤v

theorem loanable (c v : Nat) : (supported «rava» True c v ∧ ¬supported «abaye» True c v) ↔ c≤v := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold supported at *
  grind

theorem analogy (c v : Nat) : (supported «rava» True c v ∧ supported «abaye» False c v) ↔ c≤v := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold supported at *
  grind

end Talmud.CollateralCredibility
