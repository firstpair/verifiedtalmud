import VerifiedTalmud.Catalog

namespace Talmud.SubstituteNameParallel
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 4:10:3.
MODELING: Take the alternative reported attribution and test its comparison to the earlier substitute-name dispute. The sages in the earlier comparison are not equated individually with Yehuda. -/

def liable (p : Person) (oathResult : Prop) (curseResult : Prop) := p=«rabbi-meir» ∧ oathResult ∧ curseResult

def exempt (p : Person) (oathResult : Prop) (curseResult : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬oathResult ∧ ¬curseResult

theorem parallelCriterion (oathResult : Prop) (curseResult : Prop) : (liable «rabbi-meir» oathResult curseResult ∨ exempt «rabbi-yehudah-b-ilai» oathResult curseResult) ↔ (oathResult ↔ curseResult) := by
  unfold liable exempt at *
  grind

theorem noSharedMixedReading (oathResult : Prop) (curseResult : Prop) : (liable «rabbi-meir» oathResult curseResult ∨ exempt «rabbi-yehudah-b-ilai» oathResult curseResult) → ¬liable «rabbi-meir» (¬oathResult) curseResult ∧ ¬exempt «rabbi-yehudah-b-ilai» (¬oathResult) curseResult := by
  unfold liable exempt at *
  grind

end Talmud.SubstituteNameParallel
