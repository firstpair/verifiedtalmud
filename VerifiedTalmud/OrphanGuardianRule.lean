import VerifiedTalmud.Catalog

namespace Talmud.OrphanGuardianRule
open Catalog

/- SOURCE: Arakhin 22b:12–13.
MODELING: Combine Rava's nonintervention in a standard claim with Rav Ashi's rule once the court does act. Limit appointment to this proceeding, excluding the field shown not to have belonged to the estate. -/

def defaultRule (p : Person) (ordinary : Prop) (attend : Prop) := p=rava ∧ (ordinary → ¬attend)

def safeguard (p : Person) (attend : Prop) (foreignField : Prop) (appoint : Prop) := p=«rav-ashi» ∧ (appoint ↔ attend ∧ ¬foreignField)

theorem inferringAnException (ordinary : Prop) (attend : Prop) (foreignField : Prop) (appoint : Prop) : defaultRule rava ordinary attend → safeguard «rav-ashi» attend foreignField appoint → appoint → attend ∧ ¬ordinary ∧ ¬foreignField := by
  unfold defaultRule safeguard at *
  grind

theorem whyNoGuardian (attend : Prop) (foreignField : Prop) (appoint : Prop) : safeguard «rav-ashi» attend foreignField appoint → attend → (¬appoint ↔ foreignField) := by
  unfold safeguard at *
  grind

end Talmud.OrphanGuardianRule
