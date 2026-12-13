import VerifiedTalmud.Catalog

namespace Talmud.NightLottery
open Catalog
set_option autoImplicit false

def participation (n l w : Prop) := ((n ∧ l → ¬w))

theorem avoid (n l w : Prop) (h : participation n l w) (x : n) (y : w) : ¬l := by
  unfold participation at *
  grind

theorem contrast : participation False True True ∧ ¬participation True True True ∧ participation True False True := by
  unfold participation at *
  grind

end Talmud.NightLottery
