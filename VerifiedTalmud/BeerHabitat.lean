import VerifiedTalmud.Catalog

namespace Talmud.BeerHabitat
open Catalog
set_option autoImplicit false

def risk (p : Person) (f r h : Prop) := p=«rav-huna» ∧ f ∧ r ∧ ¬h

theorem returning (f r h : Prop) (a : f ∧ r) : ¬risk «rav-huna» f r h ↔ h := by
  unfold risk at *
  grind

theorem distinguish (f r : Prop) : risk «rav-huna» f r False ∧ ¬risk «rav-huna» f r True ↔ f ∧ r := by
  unfold risk at *
  grind

end Talmud.BeerHabitat
