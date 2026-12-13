import VerifiedTalmud.Catalog

namespace Talmud.TwoPrayers
open Catalog
set_option autoImplicit false

def prayer (p : Person) (r t : Prop) := (p=«king-david» ∨ p=«habakkuk») ∧ (¬r → t)

theorem necessary (d h a b : Prop) (x : prayer «king-david» d a) (y : prayer «habakkuk» h b) (z : ¬a ∧ ¬b) : d ∧ h := by
  have distinct : «king-david» ≠ «habakkuk» := by decide
  unfold prayer at *
  grind

theorem one (d h a b : Prop) (x : prayer «king-david» d a) (y : prayer «habakkuk» h b) (z : ¬(d ∧ h)) (u : ¬a) : b ∧ ¬h := by
  have distinct : «king-david» ≠ «habakkuk» := by decide
  unfold prayer at *
  grind

end Talmud.TwoPrayers
