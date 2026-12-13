import VerifiedTalmud.Catalog

namespace Talmud.ThreeCategories
open Catalog
set_option autoImplicit false

def classification (p : Person) (a l : Prop) (n : Nat) := p=«abaye» ∧ ((n=0 ∧ ¬a ∧ ¬l) ∨ (n=1 ∧ a ∧ ¬l) ∨ (n=2 ∧ a ∧ l))

theorem middle (a l : Prop) (n : Nat) (x : classification «abaye» a l n) : (a ∧ ¬l) ↔ n=1 := by
  unfold classification at *
  grind

theorem asymmetry (a l : Prop) (n : Nat) (x : classification «abaye» a l n) : (¬l → ¬a) ↔ n≠1 := by
  unfold classification at *
  grind

end Talmud.ThreeCategories
