import VerifiedTalmud.Catalog

namespace Talmud.VisibleClothing
open Catalog
set_option autoImplicit false

def sight (p : Person) (w o : Prop) := p=«rav-ashi» ∧ (w ∨ o)

theorem inclusion (w o : Prop) : (sight «rav-ashi» w o ∧ ¬w) ↔ ¬w ∧ o := by
  unfold sight at *
  grind

theorem difference (a b : Prop) (x : sight «rav-ashi» False a) (y : ¬ sight «rav-ashi» False b) : a ∧ ¬b ∧ sight «rav-ashi» True b ∧ ¬(a ↔ b) := by
  unfold sight at *
  grind

end Talmud.VisibleClothing
