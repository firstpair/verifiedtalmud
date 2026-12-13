import VerifiedTalmud.Catalog

namespace Talmud.SweetWineSources
open Catalog

/- SOURCE: Menachot 87a:4–5.
MODELING: Restrict to sweetness from either sun or fruit after presentation. Compare Rav Ashi with the unified rejection attributed to Ravina. -/

def distinction (p : Person) (sun : Prop) (valid : Prop) := p=«rav-ashi» ∧ (valid ↔ sun)

def merged (valid : Prop) := ¬valid

theorem whereTheTextsConflict (sun : Prop) (valid : Prop) : distinction «rav-ashi» sun valid → (merged valid ↔ ¬sun) := by
  unfold distinction merged at *
  grind

theorem recoveringTheCause (sun : Prop) (valid : Prop) : distinction «rav-ashi» sun valid → ∀ v : Prop, distinction «rav-ashi» (¬sun) v → (valid ↔ ¬v) := by
  unfold distinction at *
  grind

end Talmud.SweetWineSources
