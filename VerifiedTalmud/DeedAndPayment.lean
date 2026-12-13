import VerifiedTalmud.Catalog

namespace Talmud.DeedAndPayment
open Catalog
set_option autoImplicit false

def transfer (p : Person) (d m : Prop) := p=«rav» ∧ (d ∨ m) ∨ p=«shmuel-(amora)» ∧ m

theorem difference (d m : Prop) : transfer «rav» d m ∧ ¬transfer «shmuel-(amora)» d m ↔ d ∧ ¬m := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold transfer at *
  grind

theorem common (d m : Prop) : transfer «rav» d m ∧ transfer «shmuel-(amora)» d m ↔ m := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold transfer at *
  grind

end Talmud.DeedAndPayment
