import VerifiedTalmud.Catalog

namespace Talmud.WeavingStandards
open Catalog
set_option autoImplicit false

def whorl (p : Person) (h w e : Nat) := (p=«rabbi-meir» ∧ w≤h) ∨ (p=«rabbi-yehudah-b-ilai» ∧ e≤h)

theorem split (h w e : Nat) : (whorl «rabbi-meir» h w e ∧ ¬whorl «rabbi-yehudah-b-ilai» h w e) ↔ w≤h ∧ h<e := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold whorl at *
  grind

theorem inclusion (w e : Nat) : (∀ h, whorl «rabbi-meir» h w e → whorl «rabbi-yehudah-b-ilai» h w e) ↔ e≤w := by
  have diff : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold whorl
  constructor
  · intro a
    specialize a w
    grind
  · grind

end Talmud.WeavingStandards
