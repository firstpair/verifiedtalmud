import VerifiedTalmud.Catalog

namespace Talmud.DoubleGarden
open Catalog
set_option autoImplicit false

def pass (p : Person) (w l : Nat) := p=«rav-bivi-b-abaye» ∧ (l≤2*w)

theorem revision (w l : Nat) : (pass «rav-bivi-b-abaye» w l ∧ w<l) ↔ w<l ∧ l-w≤w := by
  unfold pass at *
  grind

theorem diagonal (w l d : Nat) (h : pass «rav-bivi-b-abaye» w l) : ¬ pass «rav-bivi-b-abaye» w (l+d) ↔ 2*w-l<d := by
  unfold pass at *
  grind

end Talmud.DoubleGarden
