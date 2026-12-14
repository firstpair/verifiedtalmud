import VerifiedTalmud.Catalog

namespace Talmud.FirstMealQuantity
open Catalog
set_option autoImplicit false

def portion (p : Person) (f s t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (f+s=t ∧ f=1)

theorem total (f s t : Nat) (x : portion «rabbi-yochanan-b-napacha» f s t) : 0<t ∧ (t=1 ↔ s=0) := by
  unfold portion at *
  grind

theorem same_total (f s t a b : Nat) (x : portion «rabbi-yochanan-b-napacha» f s t) (y : portion «rabbi-yochanan-b-napacha» a b t) : f=a ∧ b=s ∧ t-1=b := by
  unfold portion at *
  grind

end Talmud.FirstMealQuantity
