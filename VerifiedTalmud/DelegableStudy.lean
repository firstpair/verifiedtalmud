import VerifiedTalmud.Catalog

namespace Talmud.DelegableStudy
open Catalog
set_option autoImplicit false

def interrupt (a b : Prop) := (¬(a ∨ b))

theorem delegation (a : Prop) : (interrupt a False ∧ ¬ interrupt a True) ↔ ¬a := by
  unfold interrupt at *
  grind

theorem compare (a b c : Prop) (x : interrupt a b) (y : ¬ interrupt a c) : ¬a ∧ ¬b ∧ c ∧ interrupt b a := by
  unfold interrupt at *
  grind

end Talmud.DelegableStudy
