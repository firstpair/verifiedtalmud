import VerifiedTalmud.Catalog

namespace Talmud.WaiverAnalogy
open Catalog

/- SOURCE: Bava Metzia 51a:20–21.
MODELING: Adopt the proposed financial analogy provisionally. A valid waiver removes this claim. Distinguish the amoraic rulings without asserting the proposed tannaitic alignment as settled. -/

def ravRule (p : Person) (remedy : Prop) := p=rav ∧ remedy

def shmuel (p : Person) (remedy : Prop) := p=«shmuel-(amora)» ∧ ¬remedy

def transfer (remedy : Prop) (conditionValid : Prop) := remedy ↔ ¬conditionValid

theorem identifyingPremise (remedy : Prop) (conditionValid : Prop) : transfer remedy conditionValid → (ravRule rav remedy ↔ ¬conditionValid) ∧ (shmuel «shmuel-(amora)» remedy ↔ conditionValid) := by
  unfold ravRule shmuel transfer at *
  grind

theorem blockingTheAnalogy (remedy : Prop) (conditionValid : Prop) : ¬transfer remedy conditionValid ↔ (ravRule rav remedy ∧ conditionValid) ∨ (shmuel «shmuel-(amora)» remedy ∧ ¬conditionValid) := by
  unfold ravRule shmuel transfer at *
  grind

end Talmud.WaiverAnalogy
