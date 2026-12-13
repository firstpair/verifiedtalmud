import VerifiedTalmud.Catalog

namespace Talmud.TwoWorlds
open Catalog

/- SOURCE: Sanhedrin 101a:13–15.
MODELING: Compare Tarfon’s rain and Joshua’s sun analogies by benefit across worlds, not intensity. Each comparator reaches this world alone. -/

def superior (p : Person) (here : Prop) (later : Prop) := p=«rabbi-tarfon» ∧ here ∧ later

def covers (p : Person) (here : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ here

theorem strictComparison (here : Prop) (later : Prop) : covers «rabbi-yehoshua-b-hananyah» here → (superior «rabbi-tarfon» here later ↔ later) := by
  unfold superior covers at *
  grind

theorem noSubstitution  : ¬superior «rabbi-tarfon» False True ∧ ¬covers «rabbi-yehoshua-b-hananyah» False := by
  unfold superior covers at *
  grind

end Talmud.TwoWorlds
