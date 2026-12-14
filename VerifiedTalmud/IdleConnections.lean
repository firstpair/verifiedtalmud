import VerifiedTalmud.Catalog

namespace Talmud.IdleConnections
open Catalog
set_option autoImplicit false

def connected (p : Person) (u t r : Prop) := p=«rav-zera» ∧ (¬u ∧ (t ∨ r))

theorem comparison (u t : Prop) : (connected «rav-zera» u t True ∧ ¬connected «rav-zera» u t False) ↔ ¬u ∧ ¬t := by
  unfold connected at *
  grind

theorem reversal (u r : Prop) : (connected «rav-zera» u True r ∧ ¬connected «rav-zera» u False r) ↔ ¬u ∧ ¬r := by
  unfold connected at *
  grind

end Talmud.IdleConnections
