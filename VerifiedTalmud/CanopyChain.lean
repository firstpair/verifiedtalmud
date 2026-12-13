import VerifiedTalmud.Catalog

namespace Talmud.CanopyChain
open Catalog

/- SOURCE: Avodah Zarah 48b:5–6.
MODELING: Separate the remnant premise from the canopy analogy. The generation of Judah ben Beteira remains unspecified. -/

def presence (passed : Prop) (remnant : Prop) (shared : Prop) := passed → remnant ∧ shared

def analogy (remnant : Prop) (shared : Prop) (impure : Prop) := remnant ∧ shared → impure

theorem derivedStatus (passed : Prop) (remnant : Prop) (shared : Prop) (impure : Prop) : presence passed remnant shared → analogy remnant shared impure → passed → impure := by
  unfold presence analogy at *
  grind

theorem failureAnalysis (passed : Prop) (remnant : Prop) (shared : Prop) (impure : Prop) : analogy remnant shared impure → passed → ¬impure → ¬presence passed remnant shared ∧ (¬remnant ∨ ¬shared) := by
  unfold presence analogy at *
  grind

end Talmud.CanopyChain
