import VerifiedTalmud.Catalog

namespace Talmud.HornCoreObjection
open Catalog
set_option autoImplicit false

def interposes (p : Person) (d s : Prop) := p=«rav-ashi» ∧ (d ∧ ¬s)

theorem exception (d s : Prop) : (d ∧ ¬interposes «rav-ashi» d s) ↔ d ∧ s := by
  unfold interposes at *
  grind

theorem gap (s : Prop) : (interposes «rav-ashi» True s ↔ interposes «rav-ashi» False s) ↔ s := by
  unfold interposes at *
  grind

end Talmud.HornCoreObjection
