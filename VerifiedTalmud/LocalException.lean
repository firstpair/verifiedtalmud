import VerifiedTalmud.Catalog

namespace Talmud.LocalException
open Catalog

/- SOURCE: Shabbat 130a:12.
MODELING: Yitzhak’s example of the town following Eliezer. Test only the scope of the reported decree. No general causal or medical conclusion. -/

def town (p : Person) (practices : Prop) (declared : Prop) (covered : Prop) := p=«rabbi-yitzhak» ∧ practices ∧ declared ∧ ¬covered

theorem universalReadingFails (practices : Prop) (declared : Prop) (covered : Prop) : town «rabbi-yitzhak» practices declared covered → ¬(declared → covered) := by
  unfold town at *
  grind

theorem practiceNotAConverse (practices : Prop) (declared : Prop) (covered : Prop) : town «rabbi-yitzhak» practices declared covered → ((declared ∧ ¬practices) → covered) ∧ ¬(declared → covered) := by
  unfold town at *
  grind

end Talmud.LocalException
