import VerifiedTalmud.Catalog

namespace Talmud.AppearanceInPrivate
open Catalog
set_option autoImplicit false

def test (p : Person) (a v : Prop) := p=«rav» ∧ (v ↔ ¬a)

theorem private_case (a v : Prop) (x : test «rav» a v) (s : Prop) (h : ¬s ∧ a) : ¬v ∧ ¬(¬s → v) := by
  unfold test at *
  grind

theorem misreading (a v s : Prop) (x : test «rav» a v) : (¬(v ↔ ¬s) ↔ (a ↔ ¬s)) := by
  unfold test at *
  grind

end Talmud.AppearanceInPrivate
