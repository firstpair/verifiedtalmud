import VerifiedTalmud.Catalog

namespace Talmud.ShoeCorrection
open Catalog

/- SOURCE: Zevachim 94b:6.
MODELING: Use Rava’s corrected teaching on shoes. Distinguish mere rinsing from actual washing and do not infer permission from water contact alone. -/

def correction (p : Person) (rinse : Prop) (wash : Prop) (allowed : Prop) := p=rava ∧ (rinse → allowed) ∧ (wash → ¬allowed)

theorem exclusivity (rinse : Prop) (wash : Prop) (allowed : Prop) : correction rava rinse wash allowed → ¬(wash ∧ rinse) := by
  unfold correction at *
  grind

theorem identifyingPractice (rinse : Prop) (wash : Prop) (allowed : Prop) : correction rava rinse wash allowed → rinse ∨ wash → (allowed ↔ rinse ∧ ¬wash) := by
  unfold correction at *
  grind

end Talmud.ShoeCorrection
