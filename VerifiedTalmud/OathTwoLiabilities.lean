import VerifiedTalmud.Catalog

namespace Talmud.OathTwoLiabilities
open Catalog
set_option autoImplicit false

def objection (p : Person) (f o l : Prop) := p=«shmuel-(amora)» ∧ ((o → f) ∧ (o ∨ l))

theorem resolve (f o l : Prop) (x : objection «shmuel-(amora)» f o l) (a : ¬f) : ¬o ∧ l := by
  unfold objection at *
  grind

theorem asymmetry (f : Prop) : (objection «shmuel-(amora)» f True False ∧ objection «shmuel-(amora)» f False True) ↔ f := by
  unfold objection at *
  grind

end Talmud.OathTwoLiabilities
