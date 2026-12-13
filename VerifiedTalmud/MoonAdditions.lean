import VerifiedTalmud.Catalog

namespace Talmud.MoonAdditions
open Catalog
set_option autoImplicit false

def formula (p : Person) (s t : Prop) := p=«shmuel-(amora)» ∧ s ∨ p=«rav» ∧ t

theorem minimal (s t : Prop) : (formula «shmuel-(amora)» s t ∧ formula «rav» s t) ↔ s ∧ t := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold formula at *
  grind

theorem revision (s t : Prop) : (formula «rav» s True ∧ ¬ formula «rav» s t ∧ formula «shmuel-(amora)» s t) ↔ s ∧ ¬t := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold formula at *
  grind

end Talmud.MoonAdditions
