import VerifiedTalmud.Catalog

namespace Talmud.BlessingSets
open Catalog
set_option autoImplicit false

def bless (p : Person) (m n : Prop) := (p=«rabbi-meir» ∧ m ∧ n) ∨ (p=«rabbi-yehudah-b-ilai» ∧ ¬m ∧ ¬n)

theorem endpoints (m n : Prop) : (bless «rabbi-meir» m n ∨ bless «rabbi-yehudah-b-ilai» m n) ↔ (m ↔ n) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold bless at *
  grind

theorem middle (m n : Prop) (x : ¬bless «rabbi-meir» m n) (y : ¬bless «rabbi-yehudah-b-ilai» m n) (q : m → n) : ¬m ∧ n := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold bless at *
  grind

end Talmud.BlessingSets
