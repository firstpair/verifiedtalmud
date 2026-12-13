import VerifiedTalmud.Catalog

namespace Talmud.LocalSignatures
open Catalog

/- SOURCE: Gittin 11a:6–8.
MODELING: Use the reported exceptional documents under Shimon ben Gamliel's location distinction. Compare a proposed uniform prohibition. -/

def location (p : Person) (localSigning : Prop) (accepted : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (accepted ↔ ¬localSigning)

def decree (accepted : Prop) := ¬accepted

theorem lossFromGeneralization (localSigning : Prop) (accepted : Prop) : location «rabban-shimon-b-gamliel-(ii)» localSigning accepted → (¬decree accepted ↔ ¬localSigning) := by
  unfold location decree at *
  grind

theorem crossingLocations (localSigning : Prop) (accepted : Prop) : location «rabban-shimon-b-gamliel-(ii)» localSigning accepted → ∀ a : Prop, location «rabban-shimon-b-gamliel-(ii)» (¬localSigning) a → ¬(accepted ↔ a) := by
  unfold location at *
  grind

end Talmud.LocalSignatures
