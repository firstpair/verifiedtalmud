import VerifiedTalmud.Catalog

namespace Talmud.DelegatedSubstitute
open Catalog
set_option autoImplicit false

def test (p : Person) (a c : Prop) := p=«rava» ∧ (a → c) ∧ ¬c

theorem reject (a c : Prop) (x : test «rava» a c) : ¬a ∧ ¬test «rava» (¬a) c := by
  unfold test at *
  grind

theorem missing (a c : Prop) (x : a) (y : ¬c) : ¬(a → c) ∧ ¬test «rava» a c := by
  unfold test at *
  grind

end Talmud.DelegatedSubstitute
