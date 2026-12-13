import VerifiedTalmud.Catalog

namespace Talmud.UkvaHabit
open Catalog
set_option autoImplicit false

def habit (p : Person) (d u a : Prop) := p=«mar-ukva» ∧ (d ∧ (d → u) ∧ (u → ¬a))

theorem analogy (d u a : Prop) (x : habit «mar-ukva» d u a) : u ∧ ¬a := by
  unfold habit at *
  grind

theorem limits (d u a : Prop) (x : habit «mar-ukva» d u a) (r : Prop) (k : d ∧ r → a) : ¬r := by
  unfold habit at *
  grind

end Talmud.UkvaHabit
