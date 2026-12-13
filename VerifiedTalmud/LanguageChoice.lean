import VerifiedTalmud.Catalog

namespace Talmud.LanguageChoice
open Catalog
set_option autoImplicit false

def language (p : Person) (l : Nat) := p=«rav-yosef-b-chiyya» ∧ (l=0 ∨ l=2)

theorem intersection (l : Nat) : (language «rav-yosef-b-chiyya» l ∧ (l=0 ∨ l=1)) ↔ l=0 := by
  unfold language at *
  grind

theorem localOnly (l : Nat) : ((l=0 ∨ l=1) ∧ ¬language «rav-yosef-b-chiyya» l) ↔ l=1 := by
  unfold language at *
  grind

end Talmud.LanguageChoice
