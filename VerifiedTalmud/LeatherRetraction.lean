import VerifiedTalmud.Catalog

namespace Talmud.LeatherRetraction
open Catalog

/- SOURCE: Zevachim 94a:13.
MODELING: Rava rejects limiting the verse to soft leather. Isolate his proposed counterexample as an article within scope that must be washed despite hardness. -/

def restriction (p : Person) (covered : Prop) (soft : Prop) (required : Prop) := p=rava ∧ (covered → required → soft)

def broad (covered : Prop) (required : Prop) := covered → required

theorem counterexampleCriterion (covered : Prop) (soft : Prop) (required : Prop) : ¬restriction rava covered soft required ↔ covered ∧ required ∧ ¬soft := by
  unfold restriction at *
  grind

theorem insufficientPremise (covered : Prop) (soft : Prop) (required : Prop) : ¬soft → broad covered required → (restriction rava covered soft required ↔ ¬covered) := by
  unfold restriction broad at *
  grind

end Talmud.LeatherRetraction
