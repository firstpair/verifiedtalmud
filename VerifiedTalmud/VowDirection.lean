import VerifiedTalmud.Catalog

namespace Talmud.VowDirection
open Catalog

/- SOURCE: Nedarim 15b:10–12.
MODELING: Distinguish two formulations in the reported Rav Kahana parallel. An existing duty defeats unilateral restriction on the other, whereas a restriction on one's own enjoyment remains. Treat formulations as exclusive. -/

def forms (restrictOther : Prop) (ownBenefit : Prop) := ¬(restrictOther ↔ ownBenefit)

def effective (owed : Prop) (restrictOther : Prop) (ownBenefit : Prop) := ownBenefit ∨ (restrictOther ∧ ¬owed)

theorem effectUnderDuty (owed : Prop) (restrictOther : Prop) (ownBenefit : Prop) : forms restrictOther ownBenefit → owed → (effective owed restrictOther ownBenefit ↔ ¬restrictOther) := by
  unfold forms effective at *
  grind

theorem effectOfRemovingDuty (restrictOther : Prop) (ownBenefit : Prop) : forms restrictOther ownBenefit → (¬(effective True restrictOther ownBenefit ↔ effective False restrictOther ownBenefit) ↔ restrictOther) := by
  unfold forms effective at *
  grind

end Talmud.VowDirection
