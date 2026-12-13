import VerifiedTalmud.Catalog

namespace Talmud.PressedFruit
open Catalog
set_option autoImplicit false

def openBarrel (p : Person) (v i n : Prop) := p=«rava» ∧ (¬v ∧ (i ∨ ¬n))

theorem specific (v n : Prop) : (openBarrel «rava» v True n ∧ ¬ openBarrel «rava» v False n) ↔ ¬v ∧ n := by
  unfold openBarrel at *
  grind

theorem separate (v i : Prop) : (openBarrel «rava» v i False ∧ ¬ openBarrel «rava» v i True) ↔ ¬v ∧ ¬i := by
  unfold openBarrel at *
  grind

end Talmud.PressedFruit
