import VerifiedTalmud.Catalog

namespace Talmud.PersonalStrictness
open Catalog
set_option autoImplicit false

def practice (p : Person) (a d c : Prop) := p=«rabbi-meir» ∧ (a ∧ (d → c) ∧ ¬c)

theorem refusal (a d c : Prop) (x : practice «rabbi-meir» a d c) : ¬d ∧ ¬(a → d) := by
  unfold practice at *
  grind

theorem infer (a d c : Prop) (x : practice «rabbi-meir» a d c) : ¬(¬d → ¬a) ∧ ¬practice «rabbi-meir» a a c := by
  unfold practice at *
  grind

end Talmud.PersonalStrictness
