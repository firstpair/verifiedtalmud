import VerifiedTalmud.Catalog

namespace Talmud.RingTwoTests
open Catalog

/- SOURCE: Shabbat 60a:3.
MODELING: For the two rings under discussion both are implements. The other result records Sabbath burden status for this wearer. -/

def pairing (p : Person) (signet : Prop) (implement : Prop) (burden : Prop) := p=«rav-nahman-b-yitzhak» ∧ (implement ∧ (burden ↔ signet))

theorem criterion (signet : Prop) (implement : Prop) (burden : Prop) : pairing «rav-nahman-b-yitzhak» signet implement burden ∧ ¬burden ↔ implement ∧ ¬signet ∧ ¬burden := by
  unfold pairing at *
  grind

theorem consequence (signet : Prop) (implement : Prop) (burden : Prop) : pairing «rav-nahman-b-yitzhak» signet implement burden ↔ pairing «rav-nahman-b-yitzhak» (¬signet) implement (¬burden) := by
  unfold pairing at *
  grind

end Talmud.RingTwoTests
