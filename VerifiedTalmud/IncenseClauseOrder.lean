import VerifiedTalmud.Catalog

namespace Talmud.IncenseClauseOrder
open Catalog

/- SOURCE: Yoma 15a:4–5.
MODELING: Use true for the Sages' order and false for Abba Shaul's. Pappa accepts different views in successive clauses. -/

def arrangement (p : Person) (opening : Prop) (middle : Prop) (closing : Prop) := p=«rav-pappa» ∧ opening ∧ ¬middle ∧ closing

theorem twoTransitions (opening : Prop) (middle : Prop) (closing : Prop) : arrangement «rav-pappa» opening middle closing → ¬(opening ↔ middle) ∧ ¬(middle ↔ closing) := by
  unfold arrangement at *
  grind

theorem determinationByEndpoints (opening : Prop) (middle : Prop) (closing : Prop) : opening → closing → (arrangement «rav-pappa» opening middle closing ↔ ¬((opening ↔ middle) ∧ (middle ↔ closing))) := by
  unfold arrangement at *
  grind

end Talmud.IncenseClauseOrder
