import VerifiedTalmud.Catalog

namespace Talmud.TaxpayingTowns
open Catalog

/- SOURCE: Jerusalem Talmud Demai 2:1:18.
MODELING: Test Immi's tax criterion against Rabbi's permission of Kefar Zemah, assuming an unqualified ban for territory counted as conquered. -/

def inference (p : Person) (taxed : Prop) (held : Prop) := p=«rabbi-ammi» ∧ (taxed → held)

def exceptional (p : Person) (permitted : Prop) := p=rabi ∧ permitted

def blanket (held : Prop) (permitted : Prop) := held → ¬permitted

theorem conflictUnderTaxation (taxed : Prop) (held : Prop) (permitted : Prop) : inference «rabbi-ammi» taxed held → exceptional rabi permitted → taxed → ¬blanket held permitted := by
  unfold inference exceptional blanket at *
  grind

theorem possibleReconciliation (taxed : Prop) (held : Prop) (permitted : Prop) : inference «rabbi-ammi» taxed held → exceptional rabi permitted → blanket held permitted → ¬taxed ∧ ¬held := by
  unfold inference exceptional blanket at *
  grind

end Talmud.TaxpayingTowns
