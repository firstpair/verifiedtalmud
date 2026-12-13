import VerifiedTalmud.Catalog

namespace Talmud.NetPurpose
open Catalog
set_option autoImplicit false

def reports (who : Person) (u s p : Prop) := who=«rav» ∧ (u ∨ s ∧ p)

theorem options (u s p : Prop) (x : reports «rav» u s p) (h : ¬u) : s ∧ p := by
  unfold reports at *
  grind

theorem scope : reports «rav» True True False ∧ reports «rav» True True True := by
  unfold reports at *
  grind

end Talmud.NetPurpose
