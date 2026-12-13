import VerifiedTalmud.Catalog

namespace Talmud.SycamoreGoals
open Catalog
set_option autoImplicit false

def evidence (p : Person) (h : Nat) (b : Prop) := p=«abaye» ∧ (h=3 ∧ b ∨ h=0 ∧ ¬b)

theorem between (h : Nat) : (¬evidence «abaye» h True ∧ ¬evidence «abaye» h False ∧ h≤3) ↔ h=1 ∨ h=2 := by
  unfold evidence at *
  grind

theorem opposed (h k : Nat) (x : evidence «abaye» h True) (y : evidence «abaye» k False) : h=k+3 ∧ ¬evidence «abaye» k True ∧ ¬evidence «abaye» h False := by
  unfold evidence at *
  grind

end Talmud.SycamoreGoals
