import VerifiedTalmud.Catalog

namespace Talmud.PriorBlemish
open Catalog

/- SOURCE: Bekhorot 33b:17–21.
MODELING: For an initially fit consecrated animal compare the scope of the ban concerning a later defect. Hold direct agency fixed. Follow the exclusion after redemption in the Gemara’s revised explanation. -/

def covered (p : Option Person) (already redeemed : Prop) :=
  ¬redeemed ∧ (¬already ∨ p=some «rabbi-meir»)

theorem gap (a r : Prop) : (covered (some «rabbi-meir») a r ∧ ¬covered none a r) ↔ a ∧ ¬r := by
  unfold covered at *
  grind

theorem identify (r : Prop) : (∀ a b : Prop, (covered none a r ↔ covered none b r) → (a ↔ b)) ↔ covered (some «rabbi-meir») True r := by
  unfold covered
  constructor
  · intro h; specialize h True False; grind
  · grind

end Talmud.PriorBlemish
