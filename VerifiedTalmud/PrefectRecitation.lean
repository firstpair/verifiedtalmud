import VerifiedTalmud.Catalog

namespace Talmud.PrefectRecitation
open Catalog
set_option autoImplicit false

def incident (p : Person) (r l d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬r ∧ l ∧ (l → ¬d))

theorem counter (r l d : Prop) (h : incident «rabbi-yochanan-b-napacha» r l d) : ¬(¬r → d) ∧ ¬d := by
  unfold incident at *
  grind

theorem exceptional (r l d : Prop) (h : incident «rabbi-yochanan-b-napacha» r l d) (a : Prop) (k : ¬r ∧ ¬a → d) : a ∧ ¬(a → r) := by
  unfold incident at *
  grind

end Talmud.PrefectRecitation
