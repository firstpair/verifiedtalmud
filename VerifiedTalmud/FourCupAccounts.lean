import VerifiedTalmud.Catalog

namespace Talmud.FourCupAccounts
open Catalog

/- SOURCE: Pesachim 110a:9–10.
MODELING: Rava attributes the adverse report to another cause despite permitting departure after four cups. Compare compatibility of an exclusive explanation with inference from a report of harm. This is narrative reasoning only. -/

def reading (p : Person) (otherCause : Prop) (countCause : Prop) := p=rava ∧ otherCause ∧ ¬countCause

def inference (harm : Prop) (countCause : Prop) := harm → countCause

theorem reportedException (harm : Prop) (otherCause : Prop) (countCause : Prop) : reading rava otherCause countCause → harm → ¬inference harm countCause := by
  unfold reading inference at *
  grind

theorem explainingTheReport (harm : Prop) (otherCause : Prop) (countCause : Prop) : harm → (harm → otherCause ∨ countCause) → ¬countCause → reading rava otherCause countCause ∧ ¬inference harm countCause := by
  unfold reading inference at *
  grind

end Talmud.FourCupAccounts
