import VerifiedTalmud.Catalog

namespace Talmud.DepositAlternatives
open Catalog

/- SOURCE: Bava Batra 52a:5.
MODELING: Compare Hisda's and Rabbah bar Huna's examples as sufficient ways to protect a minor's deposit. The two examples need not be exhaustive. -/

def first (p : Person) (scroll : Prop) (qualifies : Prop) := p=«rav-chisda» ∧ (scroll → qualifies)

def second (p : Person) (palm : Prop) (qualifies : Prop) := p=«rabbah-b-rav-huna» ∧ (palm → qualifies)

theorem noForcedConflict (scroll : Prop) (palm : Prop) (qualifies : Prop) : first «rav-chisda» scroll qualifies → second «rabbah-b-rav-huna» palm qualifies → scroll ∨ palm → qualifies := by
  unfold first second at *
  grind

theorem exhaustivenessWouldAddContent (scroll : Prop) (palm : Prop) (qualifies : Prop) : qualifies → ¬scroll → ¬palm → first «rav-chisda» scroll qualifies ∧ second «rabbah-b-rav-huna» palm qualifies ∧ ¬(qualifies → scroll ∨ palm) := by
  unfold first second at *
  grind

end Talmud.DepositAlternatives
