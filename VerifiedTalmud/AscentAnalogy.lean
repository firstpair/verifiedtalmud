import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 85a:4-6. Rabbi Zeira supports Ulla by comparison to an offering with no remaining presentation route. The objection restricts the precedent to a higher sanctity.
MODEL: Test transfer only where the precedent holds, later presentation is possible in the target, and the sanctity objection is absent.
-/
namespace Talmud.AscentAnalogy
open Catalog

def test (v : Person) (precedent possible restricted : Prop) := v=«rav-zera» ∧ precedent ∧ possible ∧ ¬restricted

theorem criterion (p f r : Prop) :
    test «rav-zera» p f False ∧ ¬test «rav-zera» p f r ↔ p ∧ f ∧ r := by
  simp [test] at * <;> grind

theorem boundary (p f r : Prop) (h : p) (n : ¬test «rav-zera» p f r) :
    (test «rav-zera» p True r ∨ test «rav-zera» p f False) ↔ (f ↔ r) := by
  simp [test] at * <;> grind

end Talmud.AscentAnalogy
