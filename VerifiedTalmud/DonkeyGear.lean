import VerifiedTalmud.Catalog

namespace Talmud.DonkeyGear
open Catalog
set_option autoImplicit false

def gear (p : Person) (r c : Prop) := p=«ulla» ∧ (r ∨ c)

theorem split (r : Prop) : gear «ulla» r True ∧ ¬gear «ulla» r False ↔ ¬r := by
  unfold gear at *
  grind

theorem agree (r : Prop) : gear «ulla» r True ∧ gear «ulla» r False ↔ r := by
  unfold gear at *
  grind

end Talmud.DonkeyGear
