import VerifiedTalmud.Catalog

namespace Talmud.EarlyDischarge
open Catalog

/- SOURCE: Bava Batra 5b:6–7.
MODELING: Lakish’s presumption concerns repayment before maturity. Isolate the later demand raising a possible alternative plea. Leave the Gemara’s question open and use strictly later demands. -/

def question (p : Person) (paid : Nat) (due : Nat) (demand : Nat) := p=«rabbi-shimon-b-lakish» ∧ (paid<due ∧ due<demand)

theorem criterion (paid : Nat) (due : Nat) (demand : Nat) (h : question «rabbi-shimon-b-lakish» paid due demand) : paid+2≤demand := by
  unfold question at *
  grind

theorem consequence (paid : Nat) (due : Nat) (demand : Nat) : ¬question «rabbi-shimon-b-lakish» paid due demand ∧ question «rabbi-shimon-b-lakish» paid due (demand+1) ↔ paid<due ∧ demand=due := by
  unfold question at *
  grind

end Talmud.EarlyDischarge
