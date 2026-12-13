import VerifiedTalmud.Catalog

namespace Talmud.SanctityCountermodel
open Catalog

/- SOURCE: Yevamot 76a:11–13.
MODELING: Test Rav Sheshet's inference against Rava's alternative rabbinic restriction in the comparison case after conversion. No determination of the original priestly question. -/

def origin (p : Person) (status : Prop) (permitted : Prop) := p=«rav-sheshet» ∧ (status → ¬permitted)

def alternative (p : Person) (permitted : Prop) (capable : Prop) := p=rava ∧ (permitted ↔ ¬capable)

theorem conditionalProof (status : Prop) (permitted : Prop) (capable : Prop) : origin «rav-sheshet» status permitted → alternative rava permitted capable → permitted → ¬status ∧ ¬capable := by
  unfold origin alternative at *
  grind

theorem countermodel (status : Prop) (permitted : Prop) (capable : Prop) : alternative rava permitted capable → (¬origin «rav-sheshet» status permitted ↔ status ∧ ¬capable) := by
  unfold origin alternative at *
  grind

end Talmud.SanctityCountermodel
