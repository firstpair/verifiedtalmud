import VerifiedTalmud.Catalog

namespace Talmud.TreasuryRemainders
open Catalog

/- SOURCE: Kiddushin 54a:4.
MODELING: Test misuse of contributions in the current and old collections. The first attribution follows the parenthetical reading of Judah. -/

def treasuryRemainders (p : Person) (current : Prop) (old : Prop) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (current)) ∨ (p=«rabbi-meir» ∧ (current ∨ old))

theorem contrast (current : Prop) (old : Prop) : treasuryRemainders «rabbi-meir» current old ∧ ¬treasuryRemainders «rabbi-yehudah-b-ilai» current old ↔ old ∧ ¬current := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold treasuryRemainders; grind

theorem intersection (current : Prop) (old : Prop) : treasuryRemainders «rabbi-yehudah-b-ilai» current old ∧ treasuryRemainders «rabbi-meir» current old ↔ current := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold treasuryRemainders; grind

end Talmud.TreasuryRemainders
