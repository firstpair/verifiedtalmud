import VerifiedTalmud.Catalog

namespace Talmud.KitchenExchange
open Catalog
set_option autoImplicit false

def worry (speaker : Person) (seventh seasoning : Prop) :=
  (speaker = «rabbi-yehudah-b-ilai» ∧ ¬seventh) ∨ ¬seasoning

theorem additional (s supplied : Prop) :
    worry «rabbi-yehudah-b-ilai» s supplied ∧ supplied ↔ ¬s ∧ supplied := by
  unfold worry
  grind

theorem robust (s supplied : Prop) :
    (worry «rabbi-yehudah-b-ilai» s supplied ↔ ¬supplied) ↔ (supplied → s) := by
  unfold worry
  grind

end Talmud.KitchenExchange
