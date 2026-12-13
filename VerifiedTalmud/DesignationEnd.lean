import VerifiedTalmud.Catalog

namespace Talmud.DesignationEnd
open Catalog
set_option autoImplicit false

def status (p : Person) (h t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (t<h)

theorem dispute (h t w : Nat) : (¬status «rabbi-yochanan-b-napacha» h t ∧ t<w) ↔ h≤t ∧ t<w := by
  unfold status at *
  grind

theorem test (h w : Nat) (x : h≤w) : (¬status «rabbi-yochanan-b-napacha» h h ∧ h<w) ↔ h≠w := by
  unfold status at *
  grind

end Talmud.DesignationEnd
