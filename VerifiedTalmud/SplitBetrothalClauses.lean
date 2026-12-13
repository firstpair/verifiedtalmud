import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 10b:13-16. Rav Sheshet suggests that the latter clause follows Rabbi Akiva’s denial of betrothal under ordinary prohibitions.
MODEL: On the ordinary-prohibition branch treat each clause’s adoption of Rabbi Akiva independently. Effective renewed betrothal accounts for the first obligation and ineffective betrothal for the latter absence of claim. This proposed split is questioned.
-/
namespace Talmud.SplitBetrothalClauses
open Catalog

def test (v w : Person) (a b x y : Prop) := v=«rav-sheshet» ∧ w=«rabbi-akiva» ∧ ((x ↔ ¬a) ∧ (y ↔ b))

theorem criterion (a b : Prop) :
    test «rav-sheshet» «rabbi-akiva» a b True True ↔ ¬a ∧ b := by
  simp [test,«rav-sheshet»,«rabbi-akiva»] at * <;> grind

theorem boundary (a x y : Prop) (h : test «rav-sheshet» «rabbi-akiva» a a x y) :
    (x ↔ ¬y) ∧ ¬test «rav-sheshet» «rabbi-akiva» a a y x := by
  simp [test,«rav-sheshet»,«rabbi-akiva»] at * <;> grind

end Talmud.SplitBetrothalClauses
