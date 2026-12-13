import VerifiedTalmud.Catalog

namespace Talmud.ScrollExceptions
open Catalog
set_option autoImplicit false

def exception (p : Person) (d o r : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((¬d → ¬o ∧ ¬r) ∧ (d → o ∧ r))

theorem correlation (d o r : Prop) (h : exception «rabbi-shimon-b-lakish» d o r) : (o ↔ r) ∧ (¬o ↔ ¬d) := by
  unfold exception at *
  grind

theorem criterion (d o r : Prop) (h : exception «rabbi-shimon-b-lakish» d o r) : ¬exception «rabbi-shimon-b-lakish» (¬d) o r ∧ exception «rabbi-shimon-b-lakish» (¬d) (¬o) (¬r) := by
  unfold exception at *
  by_cases hd : d <;> grind

end Talmud.ScrollExceptions
