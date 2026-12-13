import VerifiedTalmud.Catalog

namespace Talmud.AuthorizedMeal
open Catalog
set_option autoImplicit false

def comparison (p : Person) (m f g : Prop) := p=«rabbi-haggai» ∧ (m ∧ f ∧ ¬g)

theorem mistake (m f g : Prop) (x : comparison «rabbi-haggai» m f g) : ¬(m → g) ∧ ¬(f → g) := by
  unfold comparison at *
  grind

theorem singleRule (m f g c : Prop) (x : comparison «rabbi-haggai» m f g) : ¬((f ↔ m ∧ c) ∧ (g ↔ m ∧ c)) := by
  unfold comparison at *
  grind

end Talmud.AuthorizedMeal
