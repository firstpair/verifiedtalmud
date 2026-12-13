import VerifiedTalmud.Catalog

namespace Talmud.UnfoundedSuspicion
open Catalog

/- SOURCE: Shabbat 118b:8.
MODELING: Yose’s second wish and Pappa’s claimed experience. Distinguish suspicion from proof of a transgression. -/

def desired (p : Person) (suspected : Prop) (guilty : Prop) := p=«rabbi-yose-b-chalafta» ∧ suspected ∧ ¬guilty

def report (p : Person) (suspected : Prop) (innocent : Prop) := p=«rav-pappa» ∧ suspected ∧ innocent

theorem evidenceBridge (suspected : Prop) (guilty : Prop) (innocent : Prop) : report «rav-pappa» suspected innocent → (innocent → ¬guilty) → desired «rabbi-yose-b-chalafta» suspected guilty := by
  unfold desired report at *
  grind

theorem credibilityLimit (suspected : Prop) (guilty : Prop) : desired «rabbi-yose-b-chalafta» suspected guilty → ¬(suspected → guilty) := by
  unfold desired at *
  grind

end Talmud.UnfoundedSuspicion
