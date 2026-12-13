import VerifiedTalmud.Catalog

namespace Talmud.DoubtfulReceipts
open Catalog
set_option autoImplicit false

def claim (p : Person) (d r c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (d ∧ r ∧ c)

theorem notEnough (d r : Prop) : (claim «rabbi-yochanan-b-napacha» d r True ∧ ¬ claim «rabbi-yochanan-b-napacha» d r False) ↔ d ∧ r := by
  unfold claim at *
  grind

theorem both (d r c : Prop) (x : ¬ claim «rabbi-yochanan-b-napacha» d r c) (y : claim «rabbi-yochanan-b-napacha» d True c) : ¬r ∧ ¬ claim «rabbi-yochanan-b-napacha» True r True := by
  unfold claim at *
  grind

end Talmud.DoubtfulReceipts
