import VerifiedTalmud.Catalog

namespace Talmud.KnotException
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 15:1:1.
MODELING: Use Meir’s one-handed exception only as a necessary constraint on liability. Apply the tying and untying symmetry to the listed knots. Do not infer liability from difficulty alone. -/

def fits (p : Person) (easy tie untie : Prop) :=
 p=«rabbi-meir» ∧ (tie ↔ untie) ∧ (easy → ¬tie)

theorem transfer (e t u : Prop) (h : fits «rabbi-meir» e t u) (k : u) : ¬e := by
  unfold fits at *
  grind

theorem openCase : fits «rabbi-meir» False True True ∧ fits «rabbi-meir» False False False := by
  unfold fits at *
  grind

end Talmud.KnotException
