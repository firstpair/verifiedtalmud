import VerifiedTalmud.Catalog

namespace Talmud.DailyPrecedence
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:3:9.
MODELING: Use the four-term ordering explicitly quoted in the objection. Assign strict integral positions and leave the reply’s two contexts separate. -/

def sequence (daily : Nat) (pesach : Nat) (incense : Nat) (lights : Nat) := daily<pesach ∧ pesach<incense ∧ incense<lights

theorem separation (daily : Nat) (pesach : Nat) (incense : Nat) (lights : Nat) : sequence daily pesach incense lights → daily+3≤lights := by
  unfold sequence at *
  grind

theorem tightSchedule (daily : Nat) (pesach : Nat) (incense : Nat) (lights : Nat) : sequence daily pesach incense lights → daily+3=lights → pesach=daily+1 ∧ incense=daily+2 := by
  unfold sequence at *
  grind

end Talmud.DailyPrecedence
