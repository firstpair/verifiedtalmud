import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:5:5. Bar Kappara does not require use of ashes or blood for the exceptions to destructive work.
MODEL: Compare his exception with a proposed requirement of the corresponding product. Assume a purely destructive case and mutually exclusive work categories.
-/
namespace Talmud.DestructiveWorkException
open Catalog

def test (v : Person) (f h a b r : Prop) := v=«bar-kappara» ∧ (¬(f ∧ h) ∧ (f ∨ h) ∧ (r → f ∧ a ∨ h ∧ b))

theorem criterion (f h a b : Prop) (q : test «bar-kappara» f h a b False) :
    ¬test «bar-kappara» f h a b True ↔ f ∧ ¬a ∨ h ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (f h a b : Prop) (q : test «bar-kappara» f h a b False) :
    (test «bar-kappara» f h a b True ↔ test «bar-kappara» f h b a True) ↔ (a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.DestructiveWorkException
