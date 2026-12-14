import VerifiedTalmud.Catalog

namespace Talmud.ImageIntent
open Catalog
set_option autoImplicit false

def illustrates (p : Person) (h d m : Prop) := ¬h ∧ ¬d ∧ m ∧ p=«abaye»

theorem remaining (h d m : Prop) : (illustrates «abaye» h d m ∧ ¬illustrates «rava» h d m) ↔ ¬h ∧ ¬d ∧ m := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold illustrates at *
  grind

theorem rejection (h d m : Prop) (x : h ∨ d) : ¬illustrates «abaye» h d m ∧ ¬illustrates «rava» h d m := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold illustrates at *
  grind

end Talmud.ImageIntent
