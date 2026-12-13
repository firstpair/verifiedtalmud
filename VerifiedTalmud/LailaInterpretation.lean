import VerifiedTalmud.Catalog

namespace Talmud.LailaInterpretation
open Catalog
set_option autoImplicit false

def interpretation (p : Person) (a s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ a ∨ p=«rabbi-yitzhak-nappaha» ∧ s

theorem choice (a s : Prop) : (interpretation «rabbi-yochanan-b-napacha» a s ∧ interpretation «rabbi-yitzhak-nappaha» a s) ↔ a ∧ s := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yitzhak-nappaha» := by decide
  unfold interpretation at *
  grind

theorem preference (a : Prop) : (interpretation «rabbi-yitzhak-nappaha» a True ∧ ¬interpretation «rabbi-yochanan-b-napacha» a True) ↔ ¬a := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yitzhak-nappaha» := by decide
  unfold interpretation at *
  grind

end Talmud.LailaInterpretation
