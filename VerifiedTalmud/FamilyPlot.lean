import VerifiedTalmud.Catalog

namespace Talmud.FamilyPlot
open Catalog
set_option autoImplicit false

def price (p : Person) (f g r : Nat) := p=«rav» ∧ (r+g=f)

theorem deduction (f g r : Nat) (x : price «rav» f g r) : (r=f ↔ g=0) ∧ (r=0 ↔ g=f) ∧ g≤f := by
  unfold price at *
  grind

theorem revision (f g r k : Nat) (x : price «rav» f g r) : (price «rav» f (g+k) (r-k) ↔ k≤r) ∧ price «rav» (f+k) (g+k) r := by
  unfold price at *
  grind

end Talmud.FamilyPlot
