import VerifiedTalmud.Catalog

namespace Talmud.ExplicitProhibition
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:1:6.
MODELING: Yohanan distinguishes clarity of the prohibition for purposes of the stated consequence. Keep the orlah question open. -/

def rule (p : Person) (unclear : Prop) (penalty : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (unclear → ¬penalty)

theorem necessaryClarity (unclear : Prop) (penalty : Prop) : rule «rabbi-yochanan-b-napacha» unclear penalty → penalty → ¬unclear := by
  unfold rule at *
  grind

theorem undeterminedResult  : rule «rabbi-yochanan-b-napacha» False True ∧ rule «rabbi-yochanan-b-napacha» True False ∧ ¬rule «rabbi-yochanan-b-napacha» True True := by
  unfold rule at *
  grind

end Talmud.ExplicitProhibition
