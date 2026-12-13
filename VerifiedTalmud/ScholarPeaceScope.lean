import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 19a:5. Joshua ben Levi explicitly retains the warning against disparaging deceased scholars even in a time of peace.
MODEL: Contrast the stated scope with a hypothetical exception in peaceful times. Test the warning’s applicability only.
-/
namespace Talmud.ScholarPeaceScope
open Catalog

def test (v : Person) (allowException peace scholar disparaged : Prop) := v=«rabbi-yehoshua-b-levi» ∧ scholar ∧ disparaged ∧ ¬(allowException ∧ peace)

theorem criterion (p s d : Prop) :
    test «rabbi-yehoshua-b-levi» False p s d ∧ ¬test «rabbi-yehoshua-b-levi» True p s d ↔ p ∧ s ∧ d := by
  simp [test] at * <;> grind

theorem boundary (s d : Prop) :
    test «rabbi-yehoshua-b-levi» False True s d ↔ test «rabbi-yehoshua-b-levi» True False s d := by
  simp [test] at * <;> grind

end Talmud.ScholarPeaceScope
