import VerifiedTalmud.Catalog

namespace Talmud.JudicialWithdrawal
open Catalog

/- SOURCE: Sanhedrin 6b:12.
MODELING: Reish Lakish addresses declining a case with an intimidating party. Hearing arguments and knowing the likely outcome are separate stages. -/

def judicialWithdrawal (p : Person) (heard : Prop) (known : Prop) := p=«rabbi-shimon-b-lakish» ∧ (¬heard ∨ (heard ∧ ¬known))

theorem criterion (heard : Prop) (known : Prop) : ¬judicialWithdrawal «rabbi-shimon-b-lakish» heard known ↔ heard ∧ known := by
  unfold judicialWithdrawal at *
  grind

theorem consequence (known : Prop) : judicialWithdrawal «rabbi-shimon-b-lakish» False known ∧ ¬judicialWithdrawal «rabbi-shimon-b-lakish» True known ↔ known := by
  unfold judicialWithdrawal at *
  grind

end Talmud.JudicialWithdrawal
