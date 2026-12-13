import VerifiedTalmud.Catalog

namespace Talmud.DowryObjection
open Catalog

/- SOURCE: Ketubot 68b:3–7.
MODELING: Rabbi’s retained dowry claim with the protest qualification. Restrict to an earlier underpayment. The contrast is between minority and a mature bride, without determining the dowry amount. -/

def retains (p : Person) (minor : Prop) (protest : Prop) := p=rabi ∧ (minor ∨ protest)

theorem criterion (minor : Prop) (protest : Prop) : retains rabi minor True ∧ ¬retains rabi minor protest ↔ ¬minor ∧ ¬protest := by
  unfold retains at *
  grind

theorem consequence (minor : Prop) (protest : Prop) : ¬retains rabi minor protest ↔ ¬minor ∧ ¬protest := by
  unfold retains at *
  grind

end Talmud.DowryObjection
