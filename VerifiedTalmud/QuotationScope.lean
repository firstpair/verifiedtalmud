import VerifiedTalmud.Catalog

namespace Talmud.QuotationScope
open Catalog

/- SOURCE: Shevuot 36a:21–23.
MODELING: Oral and written mean a direction to adjust a quotation in each setting. Test the discarded limitation on the first report, without identifying the generation of Kahana. -/

def first (p : Person) (oral : Prop) := p=«rav-yehudah-b-yechezkel» ∧ oral

def restriction (oral : Prop) (written : Prop) := oral ∧ ¬written

theorem firstCaseInsufficient (oral : Prop) : first «rav-yehudah-b-yechezkel» oral → restriction oral False ∧ ¬restriction oral True := by
  unfold first restriction at *
  grind

theorem secondDistinguishes (oral : Prop) (written : Prop) : first «rav-yehudah-b-yechezkel» oral → (¬restriction oral written ↔ written) := by
  unfold first restriction at *
  grind

end Talmud.QuotationScope
