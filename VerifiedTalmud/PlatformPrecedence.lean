import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 7:1:22. Rabbi Eliezer and the Sages agree on preserving the High Priest’s status over a nazir’s in this case.
MODEL: Assume a choice assigning the required act to exactly one of the two. Treat the explicit priority as excluding the High Priest.
-/
namespace Talmud.PlatformPrecedence
open Catalog

def test (v : Person) (h n : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((h ∨ n) ∧ ¬(h ∧ n) ∧ ¬h)

theorem criterion (h n : Prop) :
    test «rabbi-eliezer-b-hyrcanus» h n ↔ n ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (h n : Prop) :
    (h ∨ n) ∧ ¬(h ∧ n) ∧ ¬test «rabbi-eliezer-b-hyrcanus» h n ↔ h ∧ ¬n := by
  simp [test] at * <;> grind

end Talmud.PlatformPrecedence
