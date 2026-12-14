import VerifiedTalmud.Catalog

namespace Talmud.DualUseGarment
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:3:8.
MODELING: Model the competing inferences from night-only exemption and day-and-night obligation. TimeBound concerns fringes as a category, not a specific garment. -/

def nightCase (p : Person) (nightFree : Prop) (timeBound : Prop) := p=«shimon-bar-yochai» ∧ (nightFree → timeBound)

def mixedCase (p : Person) (mixedBound : Prop) (timeBound : Prop) := p=«rabbi-ila-jerusalem» ∧ (mixedBound → ¬timeBound)

theorem competingInferences (nightFree : Prop) (mixedBound : Prop) (timeBound : Prop) : nightCase «shimon-bar-yochai» nightFree timeBound → mixedCase «rabbi-ila-jerusalem» mixedBound timeBound → ¬(nightFree ∧ mixedBound) := by
  unfold nightCase mixedCase at *
  grind

theorem allocationOfRejection (nightFree : Prop) (mixedBound : Prop) (timeBound : Prop) : nightFree → mixedBound → (nightCase «shimon-bar-yochai» nightFree timeBound ↔ ¬mixedCase «rabbi-ila-jerusalem» mixedBound timeBound) := by
  unfold nightCase mixedCase at *
  grind

end Talmud.DualUseGarment
