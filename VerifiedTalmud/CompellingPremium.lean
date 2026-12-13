import VerifiedTalmud.Catalog

namespace Talmud.CompellingPremium
open Catalog

/- SOURCE: Avodah Zarah 72a:9.
MODELING: Use the higher-price objection in Jacob of Nehar Pekod’s example. The comparison quantifies the premium only and does not infer compulsion from every increase. -/

def prices (quoted : Nat) (paid : Nat) (premium : Nat) := quoted+premium=paid

theorem exactUplift (quoted : Nat) (paid : Nat) (premium : Nat) : prices quoted paid premium → quoted=100 → paid=120 → 5*premium=quoted ∧ 6*premium=paid := by
  unfold prices at *
  grind

theorem generalComparison (quoted : Nat) (paid : Nat) (premium : Nat) : prices quoted paid premium → (5*premium≥quoted ↔ 6*premium≥paid) := by
  unfold prices at *
  grind

end Talmud.CompellingPremium
