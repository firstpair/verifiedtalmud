import VerifiedTalmud.Catalog

namespace Talmud.NazirIntent
open Catalog
set_option autoImplicit false

def oath (p : Person) (e i l : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((e → ¬l) ∧ (¬e ∧ i → l) ∧ (¬e ∧ ¬i → l))

theorem intent (e i : Prop) : oath «rav-yehudah-b-yechezkel» e i True ↔ ¬e := by
  unfold oath at *
  grind

theorem contrast (i l : Prop) : ¬(oath «rav-yehudah-b-yechezkel» True i l ∧ oath «rav-yehudah-b-yechezkel» False i l) ∧ (oath «rav-yehudah-b-yechezkel» True i False ∧ oath «rav-yehudah-b-yechezkel» False i True) := by
  unfold oath at *
  grind

end Talmud.NazirIntent
