import VerifiedTalmud.Catalog

namespace Talmud.LinkedObligations
open Catalog

/- SOURCE: Bava Kamma 87a:1–2.
MODELING: Compare the two reported arguments for Yehuda, treating each positive and negative transfer together. Initial denotes inclusion in the first cited category. No general legal conclusion. -/

def first (p : Person) (initial : Prop) (civil : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (initial ↔ civil)

def second (p : Person) (civil : Prop) (command : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (civil ↔ command)

theorem transitiveReach (initial : Prop) (civil : Prop) (command : Prop) : first «rabbi-yehudah-b-ilai» initial civil → second «rabbi-yehudah-b-ilai» civil command → (initial ↔ command) := by
  unfold first second at *
  grind

theorem locatingABreak (initial : Prop) (civil : Prop) (command : Prop) : ¬(initial ↔ command) → (first «rabbi-yehudah-b-ilai» initial civil ↔ ¬second «rabbi-yehudah-b-ilai» civil command) := by
  unfold first second at *
  grind

end Talmud.LinkedObligations
