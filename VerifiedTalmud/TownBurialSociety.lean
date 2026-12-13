import VerifiedTalmud.Catalog

namespace Talmud.TownBurialSociety
open Catalog

/- SOURCE: Moed Katan 27b:12–13.
MODELING: Compare Rav's general restriction with the exception recognized for ordinary workers when an organized group is present. Restrict the ban to this ground. -/

def initial (p : Person) (death : Prop) (banned : Prop) := p=rav ∧ (banned ↔ death)

def revised (death : Prop) (society : Prop) (banned : Prop) := banned ↔ death ∧ ¬society

theorem onlyPointOfChange (death : Prop) (society : Prop) (banned : Prop) : initial rav death banned → (¬revised death society banned ↔ death ∧ society) := by
  unfold initial revised at *
  grind

theorem permissionAsEvidence (death : Prop) (society : Prop) (banned : Prop) : revised death society banned → death → ¬banned → society ∧ ¬initial rav death banned := by
  unfold initial revised at *
  grind

end Talmud.TownBurialSociety
