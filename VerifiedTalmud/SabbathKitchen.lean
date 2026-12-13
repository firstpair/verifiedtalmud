import VerifiedTalmud.Catalog

namespace Talmud.SabbathKitchen
open Catalog

/- SOURCE: Bava Kamma 71a:16.
MODELING: Compare permission to the cook for inadvertent cooking. Restrict the comparison to that case and distinguish elapsed Sabbath from ongoing Sabbath. -/

def sabbathKitchen (p : Person) (inadvertent : Prop) (later : Prop) :=
 (p=«rabbi-meir» ∧ (inadvertent)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (inadvertent ∧ later))

theorem contrast (inadvertent : Prop) (later : Prop) : sabbathKitchen «rabbi-meir» inadvertent later ∧ ¬sabbathKitchen «rabbi-yehudah-b-ilai» inadvertent later ↔ inadvertent ∧ ¬later := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold sabbathKitchen; grind

theorem intersection (inadvertent : Prop) (later : Prop) : sabbathKitchen «rabbi-meir» inadvertent later ∧ sabbathKitchen «rabbi-yehudah-b-ilai» inadvertent later ↔ inadvertent ∧ later := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold sabbathKitchen; grind

end Talmud.SabbathKitchen
