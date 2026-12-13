import VerifiedTalmud.Catalog

namespace Talmud.AbstentionWording
open Catalog
set_option autoImplicit false

def specified (p : Person) (e t : Prop) := p=«shmuel-(amora)» ∧ (e ∨ t)

theorem deletion (e t : Prop) (x : specified «shmuel-(amora)» e t) : ¬specified «shmuel-(amora)» False t ↔ e ∧ ¬t := by
  unfold specified at *
  grind

theorem redundancy (e t : Prop) : specified «shmuel-(amora)» e False ∧ specified «shmuel-(amora)» False t ↔ e ∧ t := by
  unfold specified at *
  grind

end Talmud.AbstentionWording
