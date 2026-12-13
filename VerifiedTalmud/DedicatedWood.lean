import VerifiedTalmud.Catalog

namespace Talmud.DedicatedWood
open Catalog
set_option autoImplicit false

def retains (p : Person) (a i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ a ∧ i

theorem discriminate (a i : Prop) : ¬(retains «rabbi-yehudah-b-ilai» a i ↔ retains «rabbi-yehudah-b-ilai» a (¬i)) ↔ a := by
  unfold retains at *
  grind

theorem infer (a i : Prop) (x : ¬retains «rabbi-yehudah-b-ilai» a i) (h : a) : ¬i ∧ retains «rabbi-yehudah-b-ilai» a (¬i) := by
  unfold retains at *
  grind

end Talmud.DedicatedWood
