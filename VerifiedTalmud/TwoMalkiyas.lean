import VerifiedTalmud.Catalog

namespace Talmud.TwoMalkiyas
open Catalog

/- SOURCE: Beitzah 28b:12–14.
MODELING: Use the two groups of three and the identified reassignment of the maidservants topic under Rav Pappa's classification. Assume all other assignments unchanged. -/

def switchRule (p : Person) (malkiyu : Nat) (malkiya : Nat) (nextU : Nat) (nextA : Nat) := p=«rav-pappa» ∧ malkiyu=3 ∧ malkiya=3 ∧ nextU+1=malkiyu ∧ nextA=malkiya+1

theorem conservation (malkiyu : Nat) (malkiya : Nat) (nextU : Nat) (nextA : Nat) : switchRule «rav-pappa» malkiyu malkiya nextU nextA → nextU+nextA=malkiyu+malkiya := by
  unfold switchRule at *
  grind

theorem relativeWeight (malkiyu : Nat) (malkiya : Nat) (nextU : Nat) (nextA : Nat) : switchRule «rav-pappa» malkiyu malkiya nextU nextA → nextA=2*nextU ∧ nextA-nextU=2 := by
  unfold switchRule at *
  grind

end Talmud.TwoMalkiyas
