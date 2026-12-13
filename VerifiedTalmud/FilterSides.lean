import VerifiedTalmud.Catalog

namespace Talmud.FilterSides
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:3:19.
MODELING: Compare the two reported cover conditions for a filter and apply the stated no-stirring qualification to Judah’s case alone. No practical advice. -/

def first (p : Person) (upper : Prop) := p=«rabbi-nehemiyah» ∧ upper

def second (p : Person) (lower : Prop) (stirred : Prop) := p=«rabbi-yehudah-b-ilai» ∧ lower ∧ ¬stirred

theorem oppositeSide (upper : Prop) (lower : Prop) (stirred : Prop) : second «rabbi-yehudah-b-ilai» lower stirred ∧ ¬first «rabbi-nehemiyah» upper ↔ lower ∧ ¬upper ∧ ¬stirred := by
  unfold first second at *
  grind

theorem twoCovers (upper : Prop) (lower : Prop) (stirred : Prop) : upper → lower → (¬(first «rabbi-nehemiyah» upper ↔ second «rabbi-yehudah-b-ilai» lower stirred) ↔ stirred) := by
  unfold first second at *
  grind

end Talmud.FilterSides
