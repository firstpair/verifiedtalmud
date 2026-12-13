import VerifiedTalmud.Catalog

namespace Talmud.ReturnAfterMixedExits
open Catalog
set_option autoImplicit false

def returnCase (a b r : Prop) := ((a ↔ ¬b) ∧ (r ↔ ¬b))

theorem initial (a b r : Prop) (h : returnCase a b r) : (r ↔ a) ∧ ¬(r ↔ b) := by
  unfold returnCase at *
  grind

theorem reverseOrder (a b r : Prop) (h : returnCase a b r) : returnCase b a (¬r) ∧ ¬returnCase b a r := by
  unfold returnCase at *
  grind

end Talmud.ReturnAfterMixedExits
