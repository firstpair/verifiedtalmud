import VerifiedTalmud.Catalog

namespace Talmud.RegionalCustom
open Catalog
set_option autoImplicit false

def barred (p : Person) (a e : Prop) := p=«abaye» ∧ a ∨ p=«rav-ashi» ∧ ¬e

theorem split (a e : Prop) : (barred «abaye» a e ↔ barred «rav-ashi» a e) ↔ (a ↔ ¬e) := by
  have distinct : «abaye» ≠ «rav-ashi» := by decide
  unfold barred at *
  grind

theorem unique (a e : Prop) : (barred «abaye» a e ∧ ¬ barred «rav-ashi» a e) ↔ a ∧ e := by
  have distinct : «abaye» ≠ «rav-ashi» := by decide
  unfold barred at *
  grind

end Talmud.RegionalCustom
