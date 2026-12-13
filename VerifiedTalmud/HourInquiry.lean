import VerifiedTalmud.Catalog

namespace Talmud.HourInquiry
open Catalog
set_option autoImplicit false

def fit (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a≤b+30 ∧ b≤a+30)

theorem sameHour (a b : Nat) (h : a<60) (k : b<60) : fit «rabbi-yehudah-b-ilai» a 30 ∧ fit «rabbi-yehudah-b-ilai» b 30 := by
  unfold fit at *
  grind

theorem limit (a b t : Nat) (h : fit «rabbi-yehudah-b-ilai» a t) (k : fit «rabbi-yehudah-b-ilai» b t) : a≤b+60 ∧ b≤a+60 := by
  unfold fit at *
  grind

end Talmud.HourInquiry
