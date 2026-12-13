import VerifiedTalmud.Catalog

namespace Talmud.JerichoPause
open Catalog
set_option autoImplicit false

def recital (p : Person) (a b : Prop) := (p=«rabbi-meir» ∧ ¬a) ∨ (p=«rabbi-yehudah-b-ilai» ∧ a ∧ ¬b)

theorem alternatives (a b : Prop) : (recital «rabbi-meir» a b ∨ recital «rabbi-yehudah-b-ilai» a b) ↔ ¬a ∨ ¬b := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold recital at *
  grind

theorem silence (b : Prop) : (recital «rabbi-meir» False b ∧ recital «rabbi-yehudah-b-ilai» True b) ↔ ¬b := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold recital at *
  grind

end Talmud.JerichoPause
