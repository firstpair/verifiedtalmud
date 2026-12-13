import VerifiedTalmud.Catalog

namespace Talmud.HagronyaObjection
open Catalog
set_option autoImplicit false

def alternative (p : Person) (b d x : Prop) := p=«rav-hilkiya-of-hagronya» ∧ ((d → b ∨ x) ∧ ¬b)

theorem burden (b d x : Prop) (h : alternative «rav-hilkiya-of-hagronya» b d x) : (d → x) ∧ (¬x → ¬d) := by
  unfold alternative at *
  grind

theorem limit (b x : Prop) : (alternative «rav-hilkiya-of-hagronya» b True x ∧ alternative «rav-hilkiya-of-hagronya» b False x) ↔ ¬b ∧ x := by
  unfold alternative at *
  grind

end Talmud.HagronyaObjection
