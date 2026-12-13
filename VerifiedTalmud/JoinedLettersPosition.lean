import VerifiedTalmud.Catalog

namespace Talmud.JoinedLettersPosition
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:9:7.
MODELING: Follow the Hebrew, which places the valid example below and the invalid one above, the reverse of the English. Test exactly one join and leave the open examples unresolved. -/

def approved (p : Person) (upper : Prop) (lower : Prop) := p=«rabbi-yochanan-b-napacha» ∧ lower ∧ ¬upper

def translated (upper : Prop) (lower : Prop) := upper ∧ ¬lower

theorem totalReversal (upper : Prop) (lower : Prop) : (upper ↔ ¬lower) → (approved «rabbi-yochanan-b-napacha» upper lower ↔ ¬translated upper lower) := by
  unfold approved translated at *
  grind

theorem undeterminedJoins (upper : Prop) (lower : Prop) : ¬approved «rabbi-yochanan-b-napacha» upper lower ∧ ¬translated upper lower ↔ (upper ↔ lower) := by
  unfold approved translated at *
  grind

end Talmud.JoinedLettersPosition
