import VerifiedTalmud.Catalog

namespace Talmud.JudicialDiscretion
open Catalog
set_option autoImplicit false

def error (p : Person) (d c r : Prop) := p=«rav-pappa» ∧ (¬d ∧ ¬(c ↔ r))

theorem reverseChoice (d c r : Prop) (x : error «rav-pappa» d c r) : ¬error «rav-pappa» d (¬c) r ∧ ¬error «rav-pappa» d c (¬r) := by
  unfold error at *
  grind

theorem either (d c r : Prop) : (error «rav-pappa» d c r ∨ error «rav-pappa» d (¬c) r) ↔ ¬d := by
  unfold error at *
  grind

end Talmud.JudicialDiscretion
