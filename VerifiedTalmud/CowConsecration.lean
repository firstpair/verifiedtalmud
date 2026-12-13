import VerifiedTalmud.Catalog

namespace Talmud.CowConsecration
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 2:2:1.
MODELING: Judah limits the school’s report to sacrificial language. Test the necessity of both explicit designation and the cow’s rising for that conditional pledge, not whether the speaker becomes a nazir. -/

def triggered (p : Person) (explicitPledge rose : Prop) :=
 p=«rabbi-yehudah-b-ilai» ∧ explicitPledge ∧ rose

theorem failure (r e : Prop) : r ∧ ¬triggered «rabbi-yehudah-b-ilai» e r ↔ r ∧ ¬e := by
  unfold triggered at *
  grind

theorem contrast (r e f : Prop) : triggered «rabbi-yehudah-b-ilai» e r ∧ ¬triggered «rabbi-yehudah-b-ilai» f r ↔ r ∧ e ∧ ¬f := by
  unfold triggered at *
  grind

end Talmud.CowConsecration
