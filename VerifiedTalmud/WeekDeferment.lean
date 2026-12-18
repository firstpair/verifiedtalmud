import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions

namespace Talmud.WeekDeferment
open Catalog
set_option autoImplicit false

def wait (p : Person) (a c : Nat) := p=«rava» ∧ (a+7≤c)

def citesTo (speaker listener source : Person) :=
  speaker = «ravina-(i)» ∧ listener = «rav-hanina-family-of-bride» ∧ source = «rava»

theorem week (a c : Nat) (x : a≤c) :
    citesTo «ravina-(i)» «rav-hanina-family-of-bride» «rava» ∧ wait «rava» a (c+7) ∧ (¬wait «rava» a c ↔ c-a<7) := by
  refine ⟨⟨rfl,rfl,rfl⟩, ?_⟩
  unfold wait at *
  grind

theorem common (a b c : Nat) (x : a≤b) : (wait «rava» a c ∧ wait «rava» b c) ↔ wait «rava» b c := by
  unfold wait at *
  grind

end Talmud.WeekDeferment
