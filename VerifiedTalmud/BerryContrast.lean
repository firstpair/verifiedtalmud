import VerifiedTalmud.Catalog

namespace Talmud.BerryContrast
open Catalog
set_option autoImplicit false

def defect (p : Person) (r b : Prop) (n l : Nat) := p=«rav-pappa» ∧ ((r ∨ b) ∧ l<n)

theorem thin (r b : Prop) (n l k : Nat) (x : defect «rav-pappa» r b n l) : ¬defect «rav-pappa» r b (n-k) l ↔ n-l≤k := by
  unfold defect at *
  grind

theorem color (n l : Nat) : (defect «rav-pappa» True False n l ∧ defect «rav-pappa» False True n l ∧ ¬defect «rav-pappa» False False n l) ↔ l<n := by
  unfold defect at *
  grind

end Talmud.BerryContrast
