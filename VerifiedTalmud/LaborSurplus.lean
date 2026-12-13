import VerifiedTalmud.Catalog

namespace Talmud.LaborSurplus
open Catalog
set_option autoImplicit false

/- Rav and Shmuel's pairing as identified in the English at 59a:2.
   Assume the ordinary maintenance is provided and the extra coin is absent. -/
def surplus (p : Person) (made extra : Nat) :=
  p = «shmuel-(amora)» ∧ extra = made - 5

theorem conversion (made extra : Nat) (h : surplus «shmuel-(amora)» made extra) :
    2*extra = 2*made - 10 := by
  have := h.2
  omega

theorem recover (made extra : Nat) (h : surplus «shmuel-(amora)» made extra)
    (positive : extra > 0) : made = 5 + extra := by
  have := h.2
  omega

theorem dispute_amount (made : Nat) :
    (∃ extra, surplus «shmuel-(amora)» made extra ∧ extra ≠ 0) ↔ 5 < made := by
  simp [surplus]
  omega

end Talmud.LaborSurplus
