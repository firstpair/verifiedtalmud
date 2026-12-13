import VerifiedTalmud.Catalog

namespace Talmud.OverhangLight
open Catalog
set_option autoImplicit false

def gain (p : Person) (f w : Prop) (l s : Nat) := p=«rabbi-chiyya-b-abba» ∧ (¬f ∧ ¬w ∧ l≤s)

theorem objection (f w : Prop) (l s : Nat) (h : gain «rabbi-chiyya-b-abba» f w l s) : ¬w ∧ ¬f ∧ l<s+1 := by
  unfold gain at *
  grind

theorem sensitivity (l s d : Nat) (x : gain «rabbi-chiyya-b-abba» False False l s) : gain «rabbi-chiyya-b-abba» False False (l+d) s ↔ d≤s-l := by
  unfold gain at *
  grind

end Talmud.OverhangLight
