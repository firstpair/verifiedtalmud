import VerifiedTalmud.Catalog

namespace Talmud.FermentedAfterwine
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 1:2:4.
MODELING: Compare the paired tithe purchase and bath classifications for afterwine. Keep separate the opinions concerning attribution. -/

def account (fermented : Prop) (purchasable : Prop) (invalidates : Prop) := (purchasable ↔ fermented) ∧ (invalidates ↔ ¬fermented)

theorem opposingEffects (fermented : Prop) (purchasable : Prop) (invalidates : Prop) : account fermented purchasable invalidates → (purchasable ↔ ¬invalidates) := by
  unfold account at *
  grind

theorem changeDetected (fermented : Prop) (purchasable : Prop) (invalidates : Prop) : account fermented purchasable invalidates → ∀ f b m, account f b m → ¬(purchasable ↔ b) → ¬(invalidates ↔ m) ∧ ¬(fermented ↔ f) := by
  unfold account at *
  grind

end Talmud.FermentedAfterwine
