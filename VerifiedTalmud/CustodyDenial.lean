import VerifiedTalmud.Catalog

namespace Talmud.CustodyDenial
open Catalog
set_option autoImplicit false

def classification (p : Person) (r n : Prop) := (p=«shimon-bar-yochai» ∨ p=«rav-huna») ∧ (r ↔ n)

theorem agree (r n m : Prop) (x : classification «shimon-bar-yochai» r n) (y : classification «rav-huna» r m) : (n ↔ m) ∧ (¬m ↔ ¬r) := by
  have distinct : «shimon-bar-yochai» ≠ «rav-huna» := by decide
  unfold classification at *
  grind

theorem recover (r s n m : Prop) (x : classification «shimon-bar-yochai» r n) (y : classification «rav-huna» s m) : (n ↔ ¬m) ↔ (r ↔ ¬s) := by
  have distinct : «shimon-bar-yochai» ≠ «rav-huna» := by decide
  unfold classification at *
  grind

end Talmud.CustodyDenial
