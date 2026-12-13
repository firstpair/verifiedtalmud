import VerifiedTalmud.Catalog

namespace Talmud.MaleClause
open Catalog
set_option autoImplicit false

def source (p : Person) (l c : Prop) := p=«rav-yosef-b-chiyya» ∧ (¬c ∨ l)

theorem exception (l c : Prop) : ¬source «rav-yosef-b-chiyya» l c ↔ c ∧ ¬l := by
  unfold source at *
  grind

theorem discriminator (l : Prop) : (source «rav-yosef-b-chiyya» l False ∧ ¬source «rav-yosef-b-chiyya» l True) ↔ ¬l := by
  unfold source at *
  grind

end Talmud.MaleClause
