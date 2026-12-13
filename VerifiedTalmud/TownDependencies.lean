import VerifiedTalmud.Catalog

namespace Talmud.TownDependencies
open Catalog
set_option autoImplicit false

def reversal (p : Person) (f s v : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (f ∧ ¬s ∧ ¬v)

theorem notUniform (f v : Prop) : ¬reversal «rabbi-yehudah-b-ilai» f f v ∧ ¬reversal «rabbi-yehudah-b-ilai» f v f := by
  unfold reversal at *
  grind

theorem comparison (f s : Prop) (h : reversal «rabbi-yehudah-b-ilai» f s False) : f ∧ ¬reversal «rabbi-yehudah-b-ilai» f s True := by
  unfold reversal at *
  grind

end Talmud.TownDependencies
