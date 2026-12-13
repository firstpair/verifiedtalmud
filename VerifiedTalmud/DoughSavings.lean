import VerifiedTalmud.Catalog

namespace Talmud.DoughSavings
open Catalog
set_option autoImplicit false

def savings (p : Person) (a c r : Nat) := p=«rav-chisda» ∧ c+r≤a

theorem possible (a r : Nat) : (∃ c, c>0 ∧ savings «rav-chisda» a c r) ↔ a>r := by
  unfold savings
  constructor
  · grind
  · intro h
    exact ⟨1, by grind⟩

theorem combine (a c r d : Nat) (x : savings «rav-chisda» a c r) : savings «rav-chisda» a (c+d) r ↔ d≤a-r-c := by
  unfold savings at *
  grind

end Talmud.DoughSavings
