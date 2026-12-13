import VerifiedTalmud.Catalog

namespace Talmud.GoldsmithMarket
open Catalog
set_option autoImplicit false

def dispute (authority : Person) (goldsmith : Prop) :=
  (authority = «rav» ∧ ¬goldsmith) ∨ (authority = «rabbi-chanina-b-chama» ∧ goldsmith)

theorem opposite (g : Prop) :
    dispute «rav» g ↔ ¬dispute «rabbi-chanina-b-chama» g := by
  simp [dispute,show «rav» ≠ «rabbi-chanina-b-chama» by decide,
    show «rabbi-chanina-b-chama» ≠ «rav» by decide]

theorem identifies (g h : Prop) :
    (dispute «rav» g ↔ dispute «rav» h) ↔ (g ↔ h) := by
  simp [dispute,show «rav» ≠ «rabbi-chanina-b-chama» by decide]
  grind

end Talmud.GoldsmithMarket
