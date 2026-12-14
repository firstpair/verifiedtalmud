import VerifiedTalmud.Catalog

namespace Talmud.RemediableRejection
open Catalog

/- SOURCE: Menachot 59b:19–21.
MODELING: Compare Ashi’s general implication to the examples attributed to Yehuda. Other denotes rejection in a distinct nonremediable case. No converse or universal validity is assumed. -/

def principle (p : Person) (repair : Prop) (rejected : Prop) := p=«rav-ashi» ∧ (repair → ¬rejected)

def cases (p : Person) (repair : Prop) (rejected : Prop) (other : Prop) := p=«rabbi-yehudah-b-ilai» ∧ other ∧ repair ∧ ¬rejected

theorem compatibleContrasts (repair : Prop) (rejected : Prop) (other : Prop) : cases «rabbi-yehudah-b-ilai» repair rejected other → principle «rav-ashi» repair rejected ∧ ¬(¬other ∧ ¬rejected) := by
  unfold principle cases at *
  grind

theorem undecidedConverse (other : Prop) : other → principle «rav-ashi» False True ∧ principle «rav-ashi» False False := by
  unfold principle at *
  grind

end Talmud.RemediableRejection
