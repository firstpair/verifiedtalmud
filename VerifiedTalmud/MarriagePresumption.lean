import VerifiedTalmud.Catalog

namespace Talmud.MarriagePresumption
open Catalog
set_option autoImplicit false

def status (p : Person) (b d r : Prop) := p=«rabbi-oshaya» ∧ ((b → r) ∧ (d → ¬r))

theorem conflict (b d : Prop) : (status «rabbi-oshaya» b d True ∨ status «rabbi-oshaya» b d False) ↔ ¬(b ∧ d) := by
  unfold status at *
  grind

theorem undecided (b d : Prop) : (status «rabbi-oshaya» b d True ∧ status «rabbi-oshaya» b d False) ↔ ¬b ∧ ¬d := by
  unfold status at *
  grind

end Talmud.MarriagePresumption
