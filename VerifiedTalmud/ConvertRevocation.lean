import VerifiedTalmud.Catalog

namespace Talmud.ConvertRevocation
open Catalog
set_option autoImplicit false

def explained (p : Person) (g r : Prop) := p=«rav-nachman-b-yaakov» ∧ (g ∨ r)

theorem decisive (g r : Prop) : (explained «rav-nachman-b-yaakov» g r ∧ ¬g) ↔ r ∧ ¬g := by
  unfold explained at *
  grind

theorem transfer (g r s : Prop) (h : explained «rav-nachman-b-yaakov» g r) (d : ¬s) : (explained «rav-nachman-b-yaakov» g s ↔ ¬(r ∧ ¬g)) := by
  unfold explained at *
  grind

end Talmud.ConvertRevocation
