import VerifiedTalmud.Catalog

namespace Talmud.SilentDonee
open Catalog

/- SOURCE: Bava Batra 138a:2–7.
MODELING: Shimon ben Gamliel reads later protest as evidence of the original refusal for a gift through an intermediary. Direct gifts remain under the agreed rule. Consider immediate refusal or initial silence. -/

def takes (p : Person) (middle : Prop) (immediate : Prop) (later : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (¬immediate ∧ ¬(middle ∧ later))

theorem criterion (middle : Prop) (immediate : Prop) (later : Prop) : takes «rabban-shimon-b-gamliel-(ii)» middle immediate False ∧ ¬takes «rabban-shimon-b-gamliel-(ii)» middle immediate later ↔ middle ∧ ¬immediate ∧ later := by
  unfold takes at *
  grind

theorem consequence (middle : Prop) (immediate : Prop) (later : Prop) (h : later) : takes «rabban-shimon-b-gamliel-(ii)» middle immediate later ↔ ¬middle ∧ ¬immediate := by
  unfold takes at *
  grind

end Talmud.SilentDonee
