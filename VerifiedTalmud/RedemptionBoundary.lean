import VerifiedTalmud.Catalog

namespace Talmud.RedemptionBoundary
open Catalog

/- SOURCE: Ketubot 37b:12–13.
MODELING: Ishmael son of Yohanan ben Beroka distinguishes heavenly from judicial liabilities for monetary redemption. Test the widening from severe judicial cases to lighter ones. -/

def redemptionBoundary (p : Person) (judicial : Prop) (severe : Prop) (extension : Prop) := p=«rabbi-yishmael-b-yohanan-b-berokah» ∧ (judicial ∧ (severe ∨ extension))

theorem criterion (judicial : Prop) (severe : Prop) : redemptionBoundary «rabbi-yishmael-b-yohanan-b-berokah» judicial severe True ∧ ¬redemptionBoundary «rabbi-yishmael-b-yohanan-b-berokah» judicial severe False ↔ judicial ∧ ¬severe := by
  unfold redemptionBoundary at *
  grind

theorem consequence (judicial : Prop) (severe : Prop) : ¬redemptionBoundary «rabbi-yishmael-b-yohanan-b-berokah» judicial severe True ∧ ¬redemptionBoundary «rabbi-yishmael-b-yohanan-b-berokah» judicial severe False ↔ ¬judicial := by
  unfold redemptionBoundary at *
  grind

end Talmud.RedemptionBoundary
