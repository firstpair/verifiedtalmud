import VerifiedTalmud.Catalog

namespace Talmud.RepaymentWitnesses
open Catalog

/- SOURCE: Shevuot 41a:13–14.
MODELING: Distinguish repayment witnessed from local availability of witnesses. Treat Samuel's plea as a claimed scenario rather than proof it occurred. -/

def strictRule (witnessed : Prop) (away : Prop) := witnessed ∧ ¬away

def plea (p : Person) (witnessed : Prop) (defense : Prop) := p=«shmuel-(amora)» ∧ witnessed ∧ defense

theorem absenceAbroad (witnessed : Prop) (away : Prop) (defense : Prop) : plea «shmuel-(amora)» witnessed defense → (¬strictRule witnessed away ↔ away) := by
  unfold strictRule plea at *
  grind

theorem whatThePleaEstablishes (witnessed : Prop) (away : Prop) (defense : Prop) : plea «shmuel-(amora)» witnessed defense → away → ¬strictRule witnessed away ∧ (defense → witnessed) := by
  unfold strictRule plea at *
  grind

end Talmud.RepaymentWitnesses
