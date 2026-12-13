import VerifiedTalmud.Catalog

namespace Talmud.ValuationDoubt
open Catalog
set_option autoImplicit false

def purchase (p : Person) (t a q : Prop) := p=«rabbah-bar-bar-chanah» ∧ ((q ↔ ¬t ∨ a))

theorem answers (t a q : Prop) (x : purchase «rabbah-bar-bar-chanah» t a q) : (¬q ↔ t ∧ ¬a) ∧ (t ∧ q → a) := by
  unfold purchase at *
  grind

theorem price (t : Prop) : (purchase «rabbah-bar-bar-chanah» t False False ∧ purchase «rabbah-bar-bar-chanah» t True True) ↔ t := by
  unfold purchase at *
  grind

end Talmud.ValuationDoubt
