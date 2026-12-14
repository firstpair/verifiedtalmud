import VerifiedTalmud.Catalog

namespace Talmud.ShepherdProcess
open Catalog
set_option autoImplicit false

def ordinary (p : Person) (r a c d : Prop) := p=«rav» ∧ ((r → a) ∧ (a ∧ c → d) ∧ (¬r → d))

theorem convergence (r a c d : Prop) (h : ordinary «rav» r a c d) (k : c) : d := by
  unfold ordinary at *
  grind

theorem delay (r a c d : Prop) (h : ordinary «rav» r a c d) (k : ¬d) : r ∧ a ∧ ¬c := by
  unfold ordinary at *
  grind

end Talmud.ShepherdProcess
