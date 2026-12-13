import VerifiedTalmud.Catalog

namespace Talmud.BakkolDaughter
open Catalog
set_option autoImplicit false

def family (p : Person) (d n : Prop) := (p=«rabbi-meir» ∧ ¬d ∧ ¬n) ∨ (p=«rabbi-yehudah-b-ilai» ∧ d)

theorem name (d n : Prop) (x : family «rabbi-meir» d n ∨ family «rabbi-yehudah-b-ilai» d n) (h : n) : family «rabbi-yehudah-b-ilai» d n ∧ ¬ family «rabbi-meir» d n := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold family at *
  grind

theorem weaker (d : Prop) : (family «rabbi-yehudah-b-ilai» d False ∧ family «rabbi-yehudah-b-ilai» d True) ↔ d := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold family at *
  grind

end Talmud.BakkolDaughter
