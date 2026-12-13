import VerifiedTalmud.Catalog

namespace Talmud.IndirectProsbul
open Catalog

/- SOURCE: Gittin 37a:7–8.
MODELING: Compare the direct and guarantor routes with the third debtor route invoking Rabbi Natan. Assume an enforceable chain for the last route and test the land qualification alone. -/

def basic (debtorLand : Prop) (guarantorLand : Prop) := debtorLand ∨ guarantorLand

def extended (p : Person) (debtorLand : Prop) (guarantorLand : Prop) (thirdLand : Prop) (debtChain : Prop) := p=«rabbi-natan-habavli» ∧ (debtorLand ∨ guarantorLand ∨ thirdLand ∧ debtChain)

theorem addedReach (debtorLand : Prop) (guarantorLand : Prop) (thirdLand : Prop) (debtChain : Prop) : extended «rabbi-natan-habavli» debtorLand guarantorLand thirdLand debtChain ∧ ¬basic debtorLand guarantorLand ↔ ¬debtorLand ∧ ¬guarantorLand ∧ thirdLand ∧ debtChain := by
  unfold basic extended at *
  grind

theorem failureToQualify (debtorLand : Prop) (guarantorLand : Prop) (thirdLand : Prop) (debtChain : Prop) : debtChain → (¬extended «rabbi-natan-habavli» debtorLand guarantorLand thirdLand debtChain ↔ ¬debtorLand ∧ ¬guarantorLand ∧ ¬thirdLand) := by
  unfold extended at *
  grind

end Talmud.IndirectProsbul
