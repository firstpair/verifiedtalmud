import VerifiedTalmud.Catalog

namespace Talmud.WageDenialTypes
open Catalog
set_option autoImplicit false

def denial (p : Person) (h r o : Prop) := p=«abaye» ∧ (¬(h ∧ r) ∧ (o ↔ h))

theorem classification (h r o : Prop) (x : denial «abaye» h r o) (k : h ∨ r) : (o ↔ ¬r) ∧ (r → ¬o) := by
  unfold denial at *
  grind

theorem admission (h r o : Prop) (x : denial «abaye» h r o) (y : ¬h ∧ ¬r) : ¬o ∧ ¬(¬o → r) := by
  unfold denial at *
  grind

end Talmud.WageDenialTypes
