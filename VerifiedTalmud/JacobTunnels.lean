import VerifiedTalmud.Catalog

namespace Talmud.JacobTunnels
open Catalog
set_option autoImplicit false

def concern (p : Person) (r t a : Prop) := p=«karna» ∧ (r ∧ ¬t ∧ (r ∧ t → ¬a))

theorem guarantee (r t a : Prop) (x : concern «karna» r t a) : ¬(r → t) ∧ ¬(t ↔ r) := by
  unfold concern at *
  grind

theorem possibility (r t : Prop) : (concern «karna» r t True ∧ concern «karna» r t False) ↔ r ∧ ¬t := by
  unfold concern at *
  grind

end Talmud.JacobTunnels
