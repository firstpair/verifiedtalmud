import VerifiedTalmud.Catalog

namespace Talmud.SpunThread
open Catalog

/- SOURCE: Shabbat 27b:5–6.
MODELING: Use the susceptibility criterion behind Sumkhos’s objection to spun roofing. Restrict to warp and weft, omitting unprocessed flax. Compare only the two stated accounts of when susceptibility begins. -/

def susceptible (p : Person) (warp processed : Prop) :=
  p=«rabbi-meir» ∨ ¬warp ∨ processed
def sufficient (report : Person) (criterion : Person) :=
  report=«sumkhos» ∧ ∀ w r : Prop, susceptible criterion w r

theorem gap (w r : Prop) : (susceptible «rabbi-meir» w r ∧ ¬susceptible «rabbi-yehudah-b-ilai» w r) ↔ w ∧ ¬r := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold susceptible; grind

theorem uniform : sufficient «sumkhos» «rabbi-meir» ∧ ¬sufficient «sumkhos» «rabbi-yehudah-b-ilai» := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  constructor
  · unfold sufficient susceptible; grind
  · intro k; have x := k.2 True False; unfold susceptible at x; grind

end Talmud.SpunThread
