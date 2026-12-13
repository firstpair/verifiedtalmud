import VerifiedTalmud.Catalog

namespace Talmud.CoinContext
open Catalog

/- SOURCE: Bekhorot 50b:1–8.
MODELING: Compare the opening and corrected reports transmitted by Rav Yehuda in Rav Asi’s name. Test the reach of the Torah coinage rule, leaving unspecified standards open. -/

def tyrian (speaker : Person) (revised torah fixed : Prop) := speaker=«rav-yehudah-b-yechezkel» ∧ torah ∧ (revised → fixed)

theorem removed (t f : Prop) : tyrian «rav-yehudah-b-yechezkel» False t f ∧ ¬tyrian «rav-yehudah-b-yechezkel» True t f ↔ t ∧ ¬f := by
  unfold tyrian at *
  grind

theorem same (t f : Prop) : (tyrian «rav-yehudah-b-yechezkel» False t f ↔ tyrian «rav-yehudah-b-yechezkel» True t f) ↔ (t → f) := by
  unfold tyrian at *
  grind

end Talmud.CoinContext
