import VerifiedTalmud.Catalog

namespace Talmud.FeastReversal
open Catalog
set_option autoImplicit false

def reverseMeal (p : Person) (u s : Prop) := p=«rav-pappa» ∧ (u ↔ ¬s)

theorem distinct (u s : Prop) (x : reverseMeal «rav-pappa» u s) : reverseMeal «rav-pappa» s u ∧ ¬reverseMeal «rav-pappa» u u := by
  unfold reverseMeal at *
  grind

theorem noFixed (s : Prop) : ¬(reverseMeal «rav-pappa» True s ∧ reverseMeal «rav-pappa» False s) ∧ (reverseMeal «rav-pappa» True s ↔ ¬reverseMeal «rav-pappa» False s) := by
  unfold reverseMeal at *
  grind

end Talmud.FeastReversal
