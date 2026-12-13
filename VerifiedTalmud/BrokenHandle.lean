import VerifiedTalmud.Catalog

namespace Talmud.BrokenHandle
open Catalog
set_option autoImplicit false

def challenge (p : Person) (a l : Prop) := p=«rabbah-b-nachmani» ∧ (a ∧ l)

theorem conflict (a l : Prop) (x : challenge «rabbah-b-nachmani» a l) (e : Prop) (r : e → (a → ¬l)) : ¬e ∧ ¬(a → ¬l) := by
  unfold challenge at *
  grind

theorem scope (a l : Prop) (x : challenge «rabbah-b-nachmani» a l) (d : Prop) : ((a → ¬d) ∧ l) ↔ ¬d := by
  unfold challenge at *
  grind

end Talmud.BrokenHandle
