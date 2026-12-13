import VerifiedTalmud.Catalog

namespace Talmud.TestimonyNumbers
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 6:4:1–2.
MODELING: Model Nehemiah’s numerical majority among like witnesses. Compare the explicit hundred-against-one mixed case, treated as tied. Do not extrapolate the mixed rule to arbitrary classes. -/

def outweighs (p : Person) (yes no : Nat) := p=«rabbi-nehemiyah» ∧ no<yes

theorem add (a b n : Nat) : outweighs «rabbi-nehemiyah» (a+n) (b+n) ↔ outweighs «rabbi-nehemiyah» a b := by
  unfold outweighs at *
  grind

theorem mixed : outweighs «rabbi-nehemiyah» 100 1 ∧ ¬outweighs «rabbi-nehemiyah» 1 1 := by
  unfold outweighs at *
  grind

end Talmud.TestimonyNumbers
