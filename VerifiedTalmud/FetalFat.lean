import VerifiedTalmud.Catalog

namespace Talmud.FetalFat
open Catalog
set_option autoImplicit false

def report (p : Person) (n a : Prop) := p=«rabbi-meir» ∧ n ∧ ¬a ∨ p=«rabbi-yehudah-b-ilai» ∧ ¬n ∧ a

theorem correlation (p : Person) (n a : Prop) (x : report p n a) : (a ↔ ¬n) ∧ (p=«rabbi-yehudah-b-ilai» ↔ a) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold report at *
  grind

theorem conflict (n m a : Prop) : ¬(report «rabbi-meir» n a ∧ report «rabbi-yehudah-b-ilai» m a) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold report at *
  grind

end Talmud.FetalFat
