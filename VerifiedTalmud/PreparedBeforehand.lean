import VerifiedTalmud.Catalog

namespace Talmud.PreparedBeforehand
open Catalog

/- SOURCE: Avodah Zarah 28b:9.
MODELING: For the historical Sabbath dispute compare the earlier assumption with the wider permission transmitted from Yehuda. This is solely a comparison of textual scope, with the described case assumed. -/

def preparedBeforehand (p : Person) (prepared : Prop) (carrying : Prop) (expanded : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (expanded ∨ (prepared ∧ ¬carrying))

theorem criterion (prepared : Prop) (carrying : Prop) : preparedBeforehand «rav-yehudah-b-yechezkel» prepared carrying True ∧ ¬preparedBeforehand «rav-yehudah-b-yechezkel» prepared carrying False ↔ ¬prepared ∨ carrying := by
  unfold preparedBeforehand at *
  grind

theorem consequence (prepared : Prop) (carrying : Prop) : preparedBeforehand «rav-yehudah-b-yechezkel» prepared carrying True ∧ preparedBeforehand «rav-yehudah-b-yechezkel» prepared carrying False ↔ prepared ∧ ¬carrying := by
  unfold preparedBeforehand at *
  grind

end Talmud.PreparedBeforehand
