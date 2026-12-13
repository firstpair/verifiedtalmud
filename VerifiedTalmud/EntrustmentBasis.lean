import VerifiedTalmud.Catalog

namespace Talmud.EntrustmentBasis
open Catalog

/- SOURCE: Bava Kamma 93a:14–17.
MODELING: Rabba distinguishes initial entrustment for safekeeping from initial delivery for tearing. Model the ordinary claim after a later instruction, subject to express waiver. -/

def entrustmentBasis (p : Person) (custody : Prop) (waived : Prop) := p=«rabbah-b-nachmani» ∧ (custody ∧ ¬waived)

theorem criterion (waived : Prop) : entrustmentBasis «rabbah-b-nachmani» True waived ∧ ¬entrustmentBasis «rabbah-b-nachmani» False waived ↔ ¬waived := by
  unfold entrustmentBasis at *
  grind

theorem consequence (custody : Prop) (waived : Prop) (extra : Prop) : entrustmentBasis «rabbah-b-nachmani» custody waived ∧ ¬entrustmentBasis «rabbah-b-nachmani» custody (waived ∨ extra) ↔ entrustmentBasis «rabbah-b-nachmani» custody waived ∧ extra := by
  unfold entrustmentBasis at *
  grind

end Talmud.EntrustmentBasis
