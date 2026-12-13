import VerifiedTalmud.Catalog

namespace Talmud.ImmersionHabit
open Catalog
set_option autoImplicit false

def challenge (p : Person) (m a : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (m → a)

theorem push (m a : Prop) (x : challenge «rabbi-yehudah-b-ilai» m a) (y : ¬a) : ¬m := by
  unfold challenge at *
  grind

theorem reply (m a : Prop) (x : m) : ¬challenge «rabbi-yehudah-b-ilai» m a ↔ ¬a := by
  unfold challenge at *
  grind

end Talmud.ImmersionHabit
