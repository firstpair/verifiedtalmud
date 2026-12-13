import VerifiedTalmud.Catalog

namespace Talmud.RepeatedHandful
open Catalog
set_option autoImplicit false

def reiterated (p : Person) (o t : Prop) := o ∨ p=«rav» ∧ t

theorem difference (o t : Prop) : reiterated «rav» o t ∧ ¬reiterated «shmuel-(amora)» o t ↔ ¬o ∧ t := by
  have h : «rav» ≠ «shmuel-(amora)» := by decide
  unfold reiterated at *
  grind

theorem agreement (o t : Prop) : (reiterated «rav» o t ↔ reiterated «shmuel-(amora)» o t) ↔ (t → o) := by
  have h : «rav» ≠ «shmuel-(amora)» := by decide
  unfold reiterated at *
  grind

end Talmud.RepeatedHandful
