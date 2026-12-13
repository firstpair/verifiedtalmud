import VerifiedTalmud.Catalog

namespace Talmud.PressureClaims
open Catalog
set_option autoImplicit false

def credible (p : Person) (e l : Prop) := p=«rami-b-hama» ∧ (¬e ∧ l)

theorem pressure (e : Prop) : (credible «rami-b-hama» e True ∧ ¬credible «rami-b-hama» e False) ↔ ¬e := by
  unfold credible at *
  grind

theorem proof (l : Prop) : (credible «rami-b-hama» False l ∧ ¬credible «rami-b-hama» True l) ↔ l := by
  unfold credible at *
  grind

end Talmud.PressureClaims
