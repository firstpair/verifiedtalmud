import VerifiedTalmud.Catalog

namespace Talmud.BullDates
open Catalog
set_option autoImplicit false

def returnDays (p : Person) (a b c : Nat) := p=«rav» ∧ (b=a+1 ∧ c=b+1)

theorem span (a b c : Nat) (x : returnDays «rav» a b c) : c=a+2 ∧ a≠b ∧ b≠c := by
  unfold returnDays at *
  grind

theorem missing (a b c : Nat) (h : a<b) (k : b<c) : ¬ returnDays «rav» a b c ↔ a+2<c := by
  unfold returnDays at *
  grind

end Talmud.BullDates
