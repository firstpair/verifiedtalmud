import VerifiedTalmud.Catalog

namespace Talmud.QuarryClassification
open Catalog
set_option autoImplicit false

def house (p : Person) (h q : Prop) := (p=«rabbi-meir» ∧ (h ∨ q)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ h)

theorem quarry (h q : Prop) : (house «rabbi-meir» h q ∧ ¬ house «rabbi-yehudah-b-ilai» h q) ↔ q ∧ ¬h := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold house at *
  grind

theorem field (h q : Prop) : (¬ house «rabbi-meir» h q ∧ ¬ house «rabbi-yehudah-b-ilai» h q) ↔ ¬h ∧ ¬q := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold house at *
  grind

end Talmud.QuarryClassification
