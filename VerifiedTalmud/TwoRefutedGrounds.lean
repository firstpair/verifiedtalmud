import VerifiedTalmud.Catalog

namespace Talmud.TwoRefutedGrounds
open Catalog

/- SOURCE: Nedarim 22b:4.
MODELING: Restrict Asi's exception to the reported vow invoking the divine name. Purse and child indicate disproof of the respective factual grounds. Exceptional means the exact reported pattern, not an automatic dissolution. -/

def caseRule (p : Person) (purse : Prop) (child : Prop) (namedVow : Prop) (exceptional : Prop) := p=«rabbi-assi» ∧ (exceptional ↔ namedVow ∧ purse ∧ child)

theorem oneRefutationFallsShort (purse : Prop) (child : Prop) (namedVow : Prop) (exceptional : Prop) : caseRule «rabbi-assi» purse child namedVow exceptional → namedVow → ¬(purse ↔ child) → ¬exceptional := by
  unfold caseRule at *
  grind

theorem overbroadSubstitute (purse : Prop) (child : Prop) (namedVow : Prop) (exceptional : Prop) : caseRule «rabbi-assi» purse child namedVow exceptional → namedVow → (¬(exceptional ↔ purse ∨ child) ↔ ¬(purse ↔ child)) := by
  unfold caseRule at *
  grind

end Talmud.TwoRefutedGrounds
