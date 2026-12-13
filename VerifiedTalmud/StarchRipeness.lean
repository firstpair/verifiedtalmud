import VerifiedTalmud.Catalog

namespace Talmud.StarchRipeness
open Catalog
set_option autoImplicit false

def starch (p : Person) (r f : Nat) := p=«rabbi-chiyya-b-abba» ∧ (3*r<f)

theorem last (r f : Nat) (_h : starch «rabbi-chiyya-b-abba» r f) : ¬starch «rabbi-chiyya-b-abba» (r+1) f ↔ f≤3*r+3 := by
  unfold starch at *
  grind

theorem pool (r f s g : Nat) (a : starch «rabbi-chiyya-b-abba» r f) (b : starch «rabbi-chiyya-b-abba» s g) : starch «rabbi-chiyya-b-abba» (r+s) (f+g) ∧ 3*(r+s)+2≤f+g := by
  unfold starch at *
  grind

end Talmud.StarchRipeness
