import VerifiedTalmud.Catalog

namespace Talmud.BorrowedEstate
open Catalog
set_option autoImplicit false

def charge (p : Person) (l e c : Prop) := p=«rava» ∧ l ∧ (e ∨ c)

theorem gap (l e : Prop) : charge «rava» l e True ∧ ¬charge «rava» l e False ↔ l ∧ ¬e := by
  unfold charge at *
  grind

theorem identify (l c : Prop) (a : charge «rava» l True c) : charge «rava» l False c ↔ c := by
  unfold charge at *
  grind

end Talmud.BorrowedEstate
