import VerifiedTalmud.Catalog

namespace Talmud.UncertainSite
open Catalog
set_option autoImplicit false

def barred (p : Person) (r f d : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (f ∧ (¬r ∨ d))

theorem reports (f d : Prop) : (barred «rav-yehudah-b-yechezkel» False f d ∧ ¬barred «rav-yehudah-b-yechezkel» True f d) ↔ f ∧ ¬d := by
  unfold barred at *
  grind

theorem location (r f : Prop) : (barred «rav-yehudah-b-yechezkel» r f True ↔ barred «rav-yehudah-b-yechezkel» r f False) ↔ ¬r ∨ ¬f := by
  unfold barred at *
  grind

end Talmud.UncertainSite
