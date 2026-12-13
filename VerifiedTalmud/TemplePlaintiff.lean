import VerifiedTalmud.Catalog

namespace Talmud.TemplePlaintiff
open Catalog
set_option autoImplicit false

def cases (p : Person) (o b v : Prop) := p=«rabbi-chiyya» ∧ (¬o ∧ ¬b ∧ (o ∨ b ∨ v))

theorem recover (o b v : Prop) (h : cases «rabbi-chiyya» o b v) : v ∧ ¬(o ∨ b) := by
  unfold cases at *
  grind

theorem noDirect (o b : Prop) : ¬cases «rabbi-chiyya» o b False ∧ ¬cases «rabbi-chiyya» True b True := by
  unfold cases at *
  grind

end Talmud.TemplePlaintiff
