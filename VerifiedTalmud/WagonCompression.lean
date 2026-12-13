import VerifiedTalmud.Catalog

namespace Talmud.WagonCompression
open Catalog
set_option autoImplicit false

def permit (p : Person) (f i : Prop) := ¬i ∧ (p=«shimon-bar-yochai» ∨ p=«rabbi-yehudah-b-ilai» ∧ ¬f)

theorem difference (f i : Prop) : permit «shimon-bar-yochai» f i ∧ ¬permit «rabbi-yehudah-b-ilai» f i ↔ f ∧ ¬i := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold permit at *
  grind

theorem twoReports (f g : Prop) (x : permit «rabbi-yehudah-b-ilai» f False) (y : ¬permit «rabbi-yehudah-b-ilai» g False) : ¬f ∧ g ∧ ¬(f ↔ g) := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold permit at *
  grind

end Talmud.WagonCompression
