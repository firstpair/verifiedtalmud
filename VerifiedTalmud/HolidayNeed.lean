import VerifiedTalmud.Catalog

namespace Talmud.HolidayNeed
open Catalog
set_option autoImplicit false

def permit (p : Person) (d l n : Prop) := p=«rav-ashi» ∧ ((d ∧ l) ∨ (¬d ∧ n))

theorem swap (d l n : Prop) : (permit «rav-ashi» d l n ↔ permit «rav-ashi» (¬d) l n) ↔ (l ↔ n) := by
  unfold permit at *
  grind

theorem identify (d l n : Prop) (a : permit «rav-ashi» d l n) (b : ¬n) : d ∧ l ∧ ¬permit «rav-ashi» (¬d) l n := by
  unfold permit at *
  grind

end Talmud.HolidayNeed
