import VerifiedTalmud.Catalog

namespace Talmud.InevitableOutcome
open Catalog

/- SOURCE: Shabbat 120b:4–5.
MODELING: Use the inevitable-consequence qualification in Abaye and Rava’s report about Simeon. Compare only the two stated grounds, assuming no other restrictions. -/

def simple (intended : Prop) (allowed : Prop) := allowed ↔ ¬intended

def qualified (p : Person) (intended : Prop) (inevitable : Prop) (allowed : Prop) := p=«shimon-bar-yochai» ∧ (allowed ↔ ¬intended ∧ ¬inevitable)

theorem counterexample (intended : Prop) (inevitable : Prop) (allowed : Prop) : qualified «shimon-bar-yochai» intended inevitable allowed → (¬simple intended allowed ↔ inevitable ∧ ¬intended) := by
  unfold simple qualified at *
  grind

theorem intentInsufficient (intended : Prop) (inevitable : Prop) (allowed : Prop) : inevitable → (qualified «shimon-bar-yochai» intended inevitable allowed ↔ ¬allowed) := by
  unfold qualified at *
  grind

end Talmud.InevitableOutcome
