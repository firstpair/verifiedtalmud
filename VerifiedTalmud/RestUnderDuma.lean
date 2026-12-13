import VerifiedTalmud.Catalog

namespace Talmud.RestUnderDuma
open Catalog
set_option autoImplicit false

def souls (p : Person) (m d r : Prop) := p=«shmuel-(amora)» ∧ (d ∧ (m ↔ r))

theorem shared (d r s : Prop) (x : souls «shmuel-(amora)» True d r) (y : souls «shmuel-(amora)» False d s) : r ∧ ¬s ∧ ¬(d → s) := by
  unfold souls at *
  grind

theorem diagnosis (m d r : Prop) (x : souls «shmuel-(amora)» m d r) : souls «shmuel-(amora)» (¬m) d (¬r) ∧ ¬souls «shmuel-(amora)» (¬m) d r := by
  unfold souls at *
  grind

end Talmud.RestUnderDuma
