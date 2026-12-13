import VerifiedTalmud.Catalog

namespace Talmud.ConfessionVariants
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 8:3:6.
MODELING: For the concluding dispute use Hanina's account of Simeon's fine classification and the Sages' contrary result. The earlier variant reads שאין versus שיש in the Hebrew. Do not use the inverted English variant to pair outcomes. -/

def simeon (p : Person) (effective : Prop) (liable : Prop) (principalFine : Prop) := p=«shimon-bar-yochai» ∧ principalFine ∧ ¬effective ∧ ¬liable

def sages (effective : Prop) (liable : Prop) (principalFine : Prop) := ¬principalFine ∧ effective ∧ liable

theorem commonConsequence (effective : Prop) (liable : Prop) (principalFine : Prop) : simeon «shimon-bar-yochai» effective liable principalFine ∨ sages effective liable principalFine → (effective ↔ liable) ∧ (liable ↔ ¬principalFine) := by
  unfold simeon sages at *
  grind

theorem mixedReading (effective : Prop) (liable : Prop) (principalFine : Prop) : effective → ¬liable → ¬simeon «shimon-bar-yochai» effective liable principalFine ∧ ¬sages effective liable principalFine := by
  unfold simeon sages at *
  grind

end Talmud.ConfessionVariants
