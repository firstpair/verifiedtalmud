import VerifiedTalmud.Catalog

namespace Talmud.PlateStorage
open Catalog

/- SOURCE: Yoma 7b:4–5.
MODELING: Under Abaye’s distinction the plate must be intact. Compare a further requirement of being worn to continuous acceptance while intact. -/

def plateStorage (p : Person) (intact : Prop) (worn : Prop) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (intact ∧ worn)) ∨ (p=«shimon-bar-yochai» ∧ (intact))

theorem contrast (intact : Prop) (worn : Prop) : plateStorage «shimon-bar-yochai» intact worn ∧ ¬plateStorage «rabbi-yehudah-b-ilai» intact worn ↔ intact ∧ ¬worn := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold plateStorage; grind

theorem intersection (intact : Prop) (worn : Prop) : ¬plateStorage «rabbi-yehudah-b-ilai» intact worn ∧ ¬plateStorage «shimon-bar-yochai» intact worn ↔ ¬intact := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold plateStorage; grind

end Talmud.PlateStorage
