import VerifiedTalmud.Catalog

namespace Talmud.TitleAndEnjoyment
open Catalog

/- SOURCE: Bava Kamma 90a:6–8.
MODELING: Represent only the entitlement tests in the split ownership case. Compare title alone, the benefit of either status in doubt and the demand for both. -/

def titleRule (p : Person) (title : Prop) := p=«rabbi-yehudah-b-ilai» ∧ title

def eitherRule (p : Person) (title : Prop) (useRight : Prop) := p=«rabbi-yose-b-chalafta» ∧ (title ∨ useRight)

def combined (p : Person) (title : Prop) (useRight : Prop) := p=Person.eliezer ∧ title ∧ useRight

theorem adjacentGaps (title : Prop) (useRight : Prop) : (eitherRule «rabbi-yose-b-chalafta» title useRight ∧ ¬titleRule «rabbi-yehudah-b-ilai» title ↔ useRight ∧ ¬title) ∧ (titleRule «rabbi-yehudah-b-ilai» title ∧ ¬combined Person.eliezer title useRight ↔ title ∧ ¬useRight) := by
  unfold titleRule eitherRule combined at *
  grind

theorem reunitedStatus (title : Prop) (useRight : Prop) : ((titleRule «rabbi-yehudah-b-ilai» title ↔ combined Person.eliezer title useRight) ∧ (titleRule «rabbi-yehudah-b-ilai» title ↔ eitherRule «rabbi-yose-b-chalafta» title useRight)) ↔ (title ↔ useRight) := by
  unfold titleRule eitherRule combined at *
  grind

end Talmud.TitleAndEnjoyment
