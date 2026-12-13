import VerifiedTalmud.Catalog

namespace Talmud.RingWidths
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 5:8:7.
MODELING: Rav Yehuda in Hebrew, rendered Rebbi Jehudah in English. Compare the two widths without inferring a numerical specification. -/

def profile (p : Person) (upper : Nat) (lower : Nat) := p=«rav-yehudah-b-yechezkel» ∧ lower<upper

theorem uniformWidening (upper : Nat) (lower : Nat) (change : Nat) : profile «rav-yehudah-b-yechezkel» upper lower ↔ profile «rav-yehudah-b-yechezkel» (upper+change) (lower+change) := by
  unfold profile at *
  grind

theorem lossOfTaper (upper : Nat) (lower : Nat) (change : Nat) : profile «rav-yehudah-b-yechezkel» upper lower → (¬profile «rav-yehudah-b-yechezkel» upper (lower+change) ↔ upper-lower≤change) := by
  unfold profile at *
  grind

end Talmud.RingWidths
