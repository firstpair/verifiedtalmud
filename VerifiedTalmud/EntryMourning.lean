import VerifiedTalmud.Catalog

namespace Talmud.EntryMourning
open Catalog
set_option autoImplicit false

def entry (p : Person) (i o : Prop) := p=«rabbi-meir» ∧ ¬i ∧ o ∨ p=«rabbi-yehudah-b-ilai» ∧ ¬i ∧ ¬o

theorem outside (i o : Prop) (x : entry «rabbi-meir» i o ∨ entry «rabbi-yehudah-b-ilai» i o) : (entry «rabbi-meir» i o ↔ o) ∧ (entry «rabbi-yehudah-b-ilai» i o ↔ ¬o) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold entry at *
  grind

theorem witness (i o : Prop) : (entry «rabbi-meir» i o ∨ entry «rabbi-yehudah-b-ilai» i o) ↔ ¬i := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold entry at *
  grind

end Talmud.EntryMourning
