import VerifiedTalmud.Catalog

namespace Talmud.UnresolvedAnalogues
open Catalog

/- SOURCE: Chullin 30b:8–9.
MODELING: Represent possible resolutions, not practical instructions. The school leaves three statuses open. Test two proposed analogies as extra hypotheses. -/

def analogies (hide : Prop) (cloth : Prop) (wool : Prop) := (hide → cloth) ∧ (hide → wool)

def uniform (hide : Prop) (cloth : Prop) (wool : Prop) := (hide ↔ cloth) ∧ (hide ↔ wool)

theorem transferIsConditional (hide : Prop) (cloth : Prop) (wool : Prop) : hide → (analogies hide cloth wool ↔ uniform hide cloth wool) := by
  unfold analogies uniform at *
  grind

theorem unresolvedConverse (hide : Prop) (cloth : Prop) (wool : Prop) : ¬hide → ¬(cloth ↔ wool) → analogies hide cloth wool ∧ ¬uniform hide cloth wool := by
  unfold analogies uniform at *
  grind

end Talmud.UnresolvedAnalogues
