import VerifiedTalmud.Catalog

namespace Talmud.OffspringCategories
open Catalog

/- SOURCE: Yevamot 45a:6.
MODELING: Use Yosef’s report of Rabbi’s classification only in the forward direction. No ruling is inferred for unmentioned parentage. -/

def teaching (a b : Person) (i f s c : Prop) := a=«rav-yosef-b-chiyya» ∧ b=rabi ∧ (i ∧ (f ∨ s) → c)

theorem negativeFinding (israelite : Prop) (foreign : Prop) (enslaved : Prop) (classification : Prop) : teaching «rav-yosef-b-chiyya» rabi israelite foreign enslaved classification → israelite → ¬classification → ¬foreign ∧ ¬enslaved := by
  unfold teaching at *
  grind

theorem ambiguousEvidence  : teaching «rav-yosef-b-chiyya» rabi True True False True ∧ teaching «rav-yosef-b-chiyya» rabi True False True True := by
  unfold teaching at *
  grind

end Talmud.OffspringCategories
