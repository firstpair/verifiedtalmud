import VerifiedTalmud.Catalog

namespace Talmud.WineTests
open Catalog
set_option autoImplicit false

def cups (p : Person) (t a v : Prop) := p=«rabbi-chiyya» ∧ ((v ↔ t ∧ a))

theorem failure (t a : Prop) : (cups «rabbi-chiyya» t a False ∧ cups «rabbi-chiyya» True a True) ↔ ¬t ∧ a := by
  unfold cups at *
  grind

theorem combined (t a : Prop) : (cups «rabbi-chiyya» True a False ∧ cups «rabbi-chiyya» t True False) ↔ ¬a ∧ ¬t := by
  unfold cups at *
  grind

end Talmud.WineTests
