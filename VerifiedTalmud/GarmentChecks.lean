import VerifiedTalmud.Catalog

namespace Talmud.GarmentChecks
open Catalog
set_option autoImplicit false

def permission (p : Person) (r k a : Prop) := p=«abba-shaul» ∧ (¬k ∧ (a ∨ ¬r))

theorem gap (r k : Prop) : (permission «abba-shaul» r k True ∧ ¬ permission «abba-shaul» r k False) ↔ r ∧ ¬k := by
  unfold permission at *
  grind

theorem stable (r k : Prop) : (permission «abba-shaul» r k True ↔ permission «abba-shaul» r k False) ↔ (r → k) := by
  unfold permission at *
  grind

end Talmud.GarmentChecks
