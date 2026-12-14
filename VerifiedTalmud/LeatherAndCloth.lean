import VerifiedTalmud.Catalog

namespace Talmud.LeatherAndCloth
open Catalog
set_option autoImplicit false

def laundering (p : Person) (s r w : Prop) := p=«rava» ∧ (w ∧ (¬s ∨ r))

theorem divergence (r w : Prop) : (laundering «rava» False r w ∧ ¬laundering «rava» True r w) ↔ w ∧ ¬r := by
  unfold laundering at *
  grind

theorem identify (s r w : Prop) (x : laundering «rava» s r w) (y : ¬r) : ¬s ∧ w ∧ ¬laundering «rava» True r w := by
  unfold laundering at *
  grind

end Talmud.LeatherAndCloth
