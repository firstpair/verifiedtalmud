import VerifiedTalmud.Catalog

namespace Talmud.PriorityPrayers
open Catalog
set_option autoImplicit false

/- Two prayers occupy distinct starting slots. -/
def transmitted (reporter source : Person) (mincha musaf : Nat) :=
  reporter = «rebbi-nathan-b-tobi» ∧ source = «rabbi-yochanan-b-napacha» ∧
    ¬musaf < mincha

theorem positive_order (a b : Nat) (h : a ≠ b) :
    transmitted «rebbi-nathan-b-tobi» «rabbi-yochanan-b-napacha» a b ↔ a < b := by
  simp [transmitted]
  omega

theorem hidden_assumption (a b : Nat) :
    (transmitted «rebbi-nathan-b-tobi» «rabbi-yochanan-b-napacha» a b ∧ ¬a < b)
      ↔ a = b := by
  simp [transmitted]
  omega

end Talmud.PriorityPrayers
