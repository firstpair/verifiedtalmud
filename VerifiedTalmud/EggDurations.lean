import VerifiedTalmud.Catalog

namespace Talmud.EggDurations
open Catalog
set_option autoImplicit false

def single (p : Person) (d t : Nat) := p=«rabbi-akiva» ∧ (d≤t)

theorem gap (d t : Nat) : (single «rabbi-akiva» d t ∧ ¬ single «rabbi-akiva» (3*d) t) ↔ d≤t ∧ t<3*d := by
  unfold single at *
  grind

theorem extend (d t : Nat) (h : single «rabbi-akiva» d t) : single «rabbi-akiva» (3*d) (t+2*d) ∧ (single «rabbi-akiva» (3*d) t ↔ 2*d≤t-d) := by
  unfold single at *
  grind

end Talmud.EggDurations
