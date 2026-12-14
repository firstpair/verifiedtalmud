import VerifiedTalmud.Catalog

namespace Talmud.OwnerAndMeatStatus
open Catalog
set_option autoImplicit false

def passover (p : Person) (o m r a : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ((r ↔ o ∧ m) ∧ (a ↔ o))

theorem gap (o m r a : Prop) (x : passover «rabbi-yehoshua-b-hananyah» o m r a) : (r → a) ∧ (a≠r ↔ o ∧ ¬m) := by
  unfold passover at *
  grind

theorem owner (o m r a : Prop) (x : passover «rabbi-yehoshua-b-hananyah» o m r a) (k : ¬a) : ¬o ∧ ¬r := by
  unfold passover at *
  grind

end Talmud.OwnerAndMeatStatus
