import VerifiedTalmud.Catalog

namespace Talmud.RedeemedIntact
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 4:4:5.
MODELING: Rav's reported rule concerns unblemished redemption of maintenance property. Test the later altar-sanctity argument with its implicit incompatibility premise. Defect means subsequent blemish. -/

def rule (p : Person) (intact : Prop) (ordinary : Prop) := p=rav ∧ (intact → ordinary)

def narrow (intact : Prop) (ordinary : Prop) (defect : Prop) := intact ∧ defect → ordinary

def bridge (ordinary : Prop) (altar : Prop) := altar → ordinary

theorem independentProof (intact : Prop) (ordinary : Prop) (altar : Prop) (defect : Prop) : narrow intact ordinary defect → bridge ordinary altar → ¬rule rav intact ordinary → intact ∧ ¬defect ∧ ¬altar := by
  unfold rule narrow bridge at *
  grind

theorem whenTheCounterreadingSuffices (intact : Prop) (ordinary : Prop) (defect : Prop) : defect → (rule rav intact ordinary ↔ narrow intact ordinary defect) := by
  unfold rule narrow at *
  grind

end Talmud.RedeemedIntact
