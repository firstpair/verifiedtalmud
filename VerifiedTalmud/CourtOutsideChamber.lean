import VerifiedTalmud.Catalog

namespace Talmud.CourtOutsideChamber
open Catalog
set_option autoImplicit false

def test (p : Person) (n o a : Nat) := p=«rav-yosef-b-chiyya» ∧ (o≤n ∧ a≤n-o)

theorem minority (n o : Nat) (h : o+o<n) : test «rav-yosef-b-chiyya» n o (n-o) ∧ o<n-o := by
  unfold test at *
  grind

theorem all_out (n o : Nat) (h : o≤n) : ¬(test «rav-yosef-b-chiyya» n o 1) ↔ n=o := by
  unfold test at *
  grind

end Talmud.CourtOutsideChamber
