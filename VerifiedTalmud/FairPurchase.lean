import VerifiedTalmud.Catalog

namespace Talmud.FairPurchase
open Catalog
set_option autoImplicit false

def reason (p : Person) (d c : Prop) := p=«rav-ashi» ∧ (d ∨ c)

theorem extension (d c : Prop) : reason «rav-ashi» d c ∧ ¬c ↔ d ∧ ¬c := by
  unfold reason at *
  grind

theorem independent (d : Prop) : reason «rav-ashi» d True ∧ reason «rav-ashi» d False ↔ d := by
  unfold reason at *
  grind

end Talmud.FairPurchase
