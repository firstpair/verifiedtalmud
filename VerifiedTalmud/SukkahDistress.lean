import VerifiedTalmud.Catalog

namespace Talmud.SukkahDistress
open Catalog
set_option autoImplicit false

def answer (p : Person) (d e k : Prop) := p=«rava» ∧ ((d → e) ∧ ¬k)

theorem scope (d e : Prop) (x : d) : (answer «rava» d e False ↔ e) ∧ ¬answer «rava» d e True := by
  unfold answer at *
  grind

theorem separate (d : Prop) : answer «rava» d True False ∧ ¬answer «rava» d True True ∧ (answer «rava» d False False ↔ ¬d) := by
  unfold answer at *
  grind

end Talmud.SukkahDistress
