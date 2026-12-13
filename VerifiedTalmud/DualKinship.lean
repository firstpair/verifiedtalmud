import VerifiedTalmud.Catalog

namespace Talmud.DualKinship
open Catalog
set_option autoImplicit false

def test (p : Person) (b r s : Prop) := p=«abaye» ∧ ((r ↔ b) ∧ s)

theorem overlap (b r s : Prop) (x : test «abaye» b r s) : (r ↔ s) ↔ b := by
  unfold test at *
  grind

theorem discriminator (b r s : Prop) (x : test «abaye» b r s) (h : ¬b) : s ∧ ¬r := by
  unfold test at *
  grind

end Talmud.DualKinship
