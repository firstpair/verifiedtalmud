import VerifiedTalmud.Catalog

namespace Talmud.RenewedGrief
open Catalog
set_option autoImplicit false

def timely (p : Person) (g r : Prop) := p=«shmuel-(amora)» ∧ (g ∨ r)

theorem delay (g r : Prop) : ¬(timely «shmuel-(amora)» g r ↔ timely «shmuel-(amora)» (¬g) r) ↔ ¬r := by
  unfold timely at *
  grind

theorem infer (g r : Prop) (x : timely «shmuel-(amora)» g r) (a : ¬g) : r ∧ ¬timely «shmuel-(amora)» g False := by
  unfold timely at *
  grind

end Talmud.RenewedGrief
