import VerifiedTalmud.Catalog

namespace Talmud.NullificationLiability
open Catalog
set_option autoImplicit false

def instruction (p : Person) (n f l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((n → f) ∧ (l ↔ n))

theorem delay (n f l : Prop) (x : instruction «rabbi-yochanan-b-napacha» n f l) : (f ∧ ¬l ↔ f ∧ ¬n) ∧ (l → f) := by
  unfold instruction at *
  grind

theorem distinguish (n f l a : Prop) (x : instruction «rabbi-yochanan-b-napacha» n f l) (k : a ↔ f) : (l≠a ↔ f ∧ ¬n) := by
  unfold instruction at *
  grind

end Talmud.NullificationLiability
