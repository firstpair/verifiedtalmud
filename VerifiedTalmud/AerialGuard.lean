import VerifiedTalmud.Catalog

namespace Talmud.AerialGuard
open Catalog

/- SOURCE: Gittin 79a:20–21.
MODELING: Rava contrasts legal airspace on Sabbath with protection for a writ. Assume the high basket remains within the private domain but unprotected. Test only this obstacle to delivery. -/

def gap (p : Person) (privateDomain : Prop) (secure : Prop) := p=rava ∧ (privateDomain ∧ ¬secure)

theorem criterion (privateDomain : Prop) (secure : Prop) : gap rava privateDomain secure ∧ ¬gap rava privateDomain True ↔ privateDomain ∧ ¬secure := by
  unfold gap at *
  grind

theorem consequence (privateDomain : Prop) (secure : Prop) (other : Prop) (h : privateDomain) : (gap rava privateDomain secure ↔ gap rava privateDomain other) ↔ (secure ↔ other) := by
  unfold gap at *
  grind

end Talmud.AerialGuard
