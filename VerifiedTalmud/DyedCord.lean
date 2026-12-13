import VerifiedTalmud.Catalog

namespace Talmud.DyedCord
open Catalog
set_option autoImplicit false

def path (p : Person) (a b c d : Prop) := p=«rabbi-meir» ∧ (a ∧ b ∧ c ∧ d)

theorem links (a b c d : Prop) : (path «rabbi-meir» a b True True ∧ path «rabbi-meir» True True c d) ↔ path «rabbi-meir» a b c d := by
  unfold path at *
  grind

theorem interruption (a b c d : Prop) (x : ¬ path «rabbi-meir» a b c d) (y : path «rabbi-meir» True b c d) : ¬a ∧ ¬ path «rabbi-meir» a True True True := by
  unfold path at *
  grind

end Talmud.DyedCord
