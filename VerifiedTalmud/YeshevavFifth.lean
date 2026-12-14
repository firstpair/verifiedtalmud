import VerifiedTalmud.Catalog

namespace Talmud.YeshevavFifth
open Catalog
set_option autoImplicit false

def grant (p : Person) (w d : Nat) := p=«rabbi-yeshevav» ∧ d=w ∨ p=«rabban-gamliel» ∧ 5*d≤w

theorem compatible (w d : Nat) (x : grant «rabbi-yeshevav» w d) : grant «rabban-gamliel» w d ↔ w=0 := by
  have distinct : «rabbi-yeshevav» ≠ «rabban-gamliel» := by decide
  unfold grant at *
  grind

theorem reserve (w d : Nat) (x : grant «rabban-gamliel» w d) (h : 0<d) : 4*d≤w-d ∧ ¬grant «rabbi-yeshevav» w d := by
  have distinct : «rabbi-yeshevav» ≠ «rabban-gamliel» := by decide
  unfold grant at *
  grind

end Talmud.YeshevavFifth
