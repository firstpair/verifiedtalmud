import VerifiedTalmud.Catalog

namespace Talmud.HighPriestWithdrawal
open Catalog
set_option autoImplicit false

def extension (p : Person) (t b : Prop) := p=«rav-pappa» ∧ (t ∧ (t → b))

theorem objection (t b : Prop) (x : extension «rav-pappa» t b) : b ∧ ¬(b → ¬t) := by
  unfold extension at *
  grind

theorem necessity (t b : Prop) (a : t) (h : ¬b) : ¬extension «rav-pappa» t b ∧ extension «rav-pappa» t (¬b) := by
  unfold extension at *
  grind

end Talmud.HighPriestWithdrawal
