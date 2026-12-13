import VerifiedTalmud.Catalog

namespace Talmud.SaltPlacement
open Catalog
set_option autoImplicit false

def misuse (p : Person) (l r a m : Prop) := p=«rav-matenah» ∧ ((l ∨ r ∨ a) ∧ (l → m) ∧ (r ∨ a → ¬m))

theorem exclusive (l r a m : Prop) (x : misuse «rav-matenah» l r a m) : (l ↔ m) ∧ (¬m ↔ r ∨ a) := by
  unfold misuse at *
  grind

theorem negative : misuse «rav-matenah» False True False False ∧ misuse «rav-matenah» False False True False ∧ ¬misuse «rav-matenah» True True False False := by
  unfold misuse at *
  grind

end Talmud.SaltPlacement
