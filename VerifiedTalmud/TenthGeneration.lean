import VerifiedTalmud.Catalog

namespace Talmud.TenthGeneration
open Catalog
set_option autoImplicit false

def generation (p : Person) (g : Nat) := p=«rav-yosef-b-chiyya» ∧ (g≤10)

theorem after (g k : Nat) (x : generation «rav-yosef-b-chiyya» g) : ¬generation «rav-yosef-b-chiyya» (g+k) ↔ 10-g<k := by
  unfold generation at *
  grind

theorem border (g : Nat) (h : generation «rav-yosef-b-chiyya» g) (x : ¬generation «rav-yosef-b-chiyya» (g+1)) : g=10 ∧ ¬generation «rav-yosef-b-chiyya» (g+2) := by
  unfold generation at *
  grind

end Talmud.TenthGeneration
