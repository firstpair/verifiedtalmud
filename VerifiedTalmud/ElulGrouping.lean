import VerifiedTalmud.Catalog

namespace Talmud.ElulGrouping
open Catalog

/- SOURCE: Bekhorot 57b:8–9.
MODELING: For Elul and the following Tishrei, compare reaching ten by combining births with Meir’s year start and testing Elul alone under Ben Azzai. Exclude independent Tishrei groups. -/

def ten (p : Person) (elul : Nat) (tishrei : Nat) :=
 (p=«rabbi-meir» ∧ (10≤elul+tishrei)) ∨ (p=«shimon-b-azzai» ∧ (10≤elul))

theorem contrast (elul : Nat) (tishrei : Nat) : ten «rabbi-meir» elul tishrei ∧ ¬ten «shimon-b-azzai» elul tishrei ↔ elul<10 ∧ 10-elul≤tishrei := by
  have ne : «rabbi-meir» ≠ «shimon-b-azzai» := by decide
  unfold ten; grind

theorem intersection (elul : Nat) (tishrei : Nat) : elul=5 → tishrei=5 → ten «rabbi-meir» elul tishrei ∧ ¬ten «shimon-b-azzai» elul tishrei := by
  have ne : «rabbi-meir» ≠ «shimon-b-azzai» := by decide
  unfold ten; grind

end Talmud.ElulGrouping
