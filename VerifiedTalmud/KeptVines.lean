import VerifiedTalmud.Catalog

namespace Talmud.KeptVines
open Catalog
set_option autoImplicit false

def keeping (p : Person) (a l : Prop) := p=«rabbi-akiva» ∧ (l ↔ a)

theorem silent (a l : Prop) (h : keeping «rabbi-akiva» a l) (s : ¬a) (f : Prop) (k : f) : ¬l ∧ ¬(f → l) := by
  unfold keeping at *
  grind

theorem change (a b l m : Prop) (h : keeping «rabbi-akiva» a l) (k : keeping «rabbi-akiva» b m) : (l ∧ ¬m) ↔ a ∧ ¬b := by
  unfold keeping at *
  grind

end Talmud.KeptVines
