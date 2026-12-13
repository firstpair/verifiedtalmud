import VerifiedTalmud.Catalog

namespace Talmud.MarketOrMoisture
open Catalog

/- SOURCE: Jerusalem Talmud Peah 3:1:9.
MODELING: Compare the attribution to Meir based on moist versus dry with Yose's objection grounded in market versus storage. Use only the opening exchange on onions. -/

def moisture (p : Person) (moistSplit : Prop) (separateRule : Prop) := p=«rabbi-meir» ∧ (separateRule ↔ moistSplit)

def destination (destinationSplit : Prop) (separateRule : Prop) := separateRule ↔ destinationSplit

theorem confoundedExample (moistSplit : Prop) (destinationSplit : Prop) (separateRule : Prop) : (moistSplit ↔ destinationSplit) → (moisture «rabbi-meir» moistSplit separateRule ↔ destination destinationSplit separateRule) := by
  unfold moisture destination at *
  grind

theorem testingOneFactor (moistSplit : Prop) (destinationSplit : Prop) (separateRule : Prop) : moisture «rabbi-meir» moistSplit separateRule ∧ ¬destination destinationSplit separateRule ∧ separateRule ↔ separateRule ∧ moistSplit ∧ ¬destinationSplit := by
  unfold moisture destination at *
  grind

end Talmud.MarketOrMoisture
