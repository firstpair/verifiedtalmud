import VerifiedTalmud.Catalog

namespace Talmud.InheritedTerumaReading
open Catalog

/- SOURCE: Ketubot 26a:7–8.
MODELING: Use Sheshet’s inheritance reading. Consider the two uses of this share offered in the discussion. Eating and selling denote intended uses rather than legal rights. -/

def division (p : Person) (share : Prop) (eat : Prop) (sell : Prop) := p=«rav-sheshet» ∧ (share ↔ eat ∨ sell)

theorem countercase (share : Prop) (eat : Prop) (sell : Prop) (brothersEat : Prop) : division «rav-sheshet» share eat sell → (¬(share ∧ brothersEat → eat) ↔ brothersEat ∧ sell ∧ ¬eat) := by
  unfold division at *
  grind

theorem removingAlternative (share : Prop) (eat : Prop) (sell : Prop) : division «rav-sheshet» share eat sell → ¬sell → (share ↔ eat) := by
  unfold division at *
  grind

end Talmud.InheritedTerumaReading
