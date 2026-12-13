import VerifiedTalmud.Catalog

namespace Talmud.MealDelay
open Catalog
set_option autoImplicit false

def late (p : Person) (h : Nat) (t : Prop) := p=«abaye» ∧ 6<h ∧ ¬t

theorem transition (h : Nat) (t : Prop) : (¬late «abaye» h t ∧ late «abaye» (h+1) t) ↔ h=6 ∧ ¬t := by
  unfold late at *
  grind

theorem offset (h : Nat) (x : late «abaye» h False) : 2<h-4 ∧ 1<h-5 ∧ ¬late «abaye» h True := by
  unfold late at *
  grind

end Talmud.MealDelay
