import VerifiedTalmud.Catalog

namespace Talmud.VineyardWorkerDichotomy
open Catalog

/- SOURCE: Sanhedrin 57a:18–19.
MODELING: Test Aha bar Yaakov's proposed example of an intermediate taking against the two timing cases in the objection. -/

def suggestion (p : Person) (permitted : Prop) (outright : Prop) := p=«rav-aha-b-yaakov» ∧ ¬permitted ∧ ¬outright

def splitRule (harvest : Prop) (permitted : Prop) (outright : Prop) := (harvest → permitted) ∧ (¬harvest → outright)

theorem noIntermediateCategory (harvest : Prop) (permitted : Prop) (outright : Prop) : splitRule harvest permitted outright → ¬suggestion «rav-aha-b-yaakov» permitted outright := by
  unfold suggestion splitRule at *
  grind

theorem whichPremiseMustChange (harvest : Prop) (permitted : Prop) (outright : Prop) : suggestion «rav-aha-b-yaakov» permitted outright → (¬(harvest → permitted) ↔ harvest) ∧ (¬(¬harvest → outright) ↔ ¬harvest) := by
  unfold suggestion at *
  grind

end Talmud.VineyardWorkerDichotomy
