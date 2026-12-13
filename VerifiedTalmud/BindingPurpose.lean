import VerifiedTalmud.Catalog

namespace Talmud.BindingPurpose
open Catalog
set_option autoImplicit false

def permission (p : Person) (d i : Prop) := d ∧ (p=«rav» ∨ p=«shmuel-(amora)» ∧ i)

theorem unclear (d : Prop) : (permission «rav» d False ∧ ¬permission «shmuel-(amora)» d False) ↔ d := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold permission at *
  grind

theorem robust (d i : Prop) (x : permission «shmuel-(amora)» d i) : permission «rav» d i ∧ ¬permission «shmuel-(amora)» (¬d) i := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold permission at *
  grind

end Talmud.BindingPurpose
