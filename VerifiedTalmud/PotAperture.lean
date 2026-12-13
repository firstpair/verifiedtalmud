import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 10:6:3. Isaac bar Orion restricts Shimon's disagreement to plucking away from the opening. Compare the plain wording of 10:6:1.
MODEL: Determine liability in a single pot case from existence of the hole and alignment. Alignment requires an actual hole.
-/
namespace Talmud.PotAperture
open Catalog

def liable (reading : Person) (hole aligned : Prop) :=
  reading = «isaac-b-orion» ∧ hole ∧ aligned

theorem remainingDispute (h a : Prop) :
    (h ∧ ¬ liable «isaac-b-orion» h a) ↔ h ∧ ¬ a := by
  simp [liable]
  grind

theorem exception (h a : Prop) (k : a → h) :
    (liable «isaac-b-orion» h a ∧ ¬ liable «shimon-bar-yochai» h a) ↔ a := by
  simp [liable, «isaac-b-orion», «shimon-bar-yochai»]
  grind

theorem locationMatters (rule : Prop → Prop) :
    ¬ ((rule True ↔ liable «isaac-b-orion» True True) ∧
      (rule True ↔ liable «isaac-b-orion» True False)) := by
  simp [liable]

end Talmud.PotAperture
