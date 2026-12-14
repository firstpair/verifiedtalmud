import VerifiedTalmud.Catalog

namespace Talmud.TestimonyCondition
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 16:3:2.
MODELING: Compare Yehuda's paired evidence requirement with a reading limited to the single emphasized feature. Keep both as necessary tests only. -/

def strictRule (p : Person) (nose : Prop) (jaw : Prop) (admitted : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (admitted → nose ∧ jaw)

def limited (nose : Prop) (admitted : Prop) := admitted → nose

theorem scopeInclusion (nose : Prop) (jaw : Prop) (admitted : Prop) : strictRule «rav-yehudah-b-yechezkel» nose jaw admitted → limited nose admitted := by
  unfold strictRule limited at *
  grind

theorem separatingObservation (nose : Prop) (jaw : Prop) (admitted : Prop) : limited nose admitted ∧ ¬strictRule «rav-yehudah-b-yechezkel» nose jaw admitted ↔ admitted ∧ nose ∧ ¬jaw := by
  unfold strictRule limited at *
  grind

end Talmud.TestimonyCondition
