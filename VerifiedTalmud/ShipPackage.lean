import VerifiedTalmud.Catalog

namespace Talmud.ShipPackage
open Catalog
set_option autoImplicit false

def boat (p : Person) (e f b r : Prop) := p=«sumkhos» ∧ (e ∧ f ∧ ¬b ∧ (r → (f ↔ b)))

theorem distinct (e f b r : Prop) (h : boat «sumkhos» e f b r) : ¬r ∧ ¬(e → b) := by
  unfold boat at *
  grind

theorem alternative (e r : Prop) : (boat «sumkhos» e True False r ∨ boat «sumkhos» e False False r) ↔ e ∧ ¬r := by
  unfold boat at *
  grind

end Talmud.ShipPackage
