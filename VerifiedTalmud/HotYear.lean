import VerifiedTalmud.Catalog

namespace Talmud.HotYear
open Catalog
set_option autoImplicit false

def request (p : Person) (h r : Prop) := p=«rav» ∧ (h → r)

theorem amend (h r : Prop) : (request «rav» h r ∧ ¬(h ∧ r)) ↔ ¬h := by
  unfold request at *
  grind

theorem failure (h r : Prop) : ¬request «rav» h r ↔ h ∧ ¬r := by
  unfold request at *
  grind

end Talmud.HotYear
