import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 37b:17-18. The reply permits a distinction even for Rabbi Eliezer between the larger inclusion and the oath of testimony.
MODEL: Test compatibility with his broad inclusion by requiring it for liability in the second matter without requiring the converse. The predicate checks the proposed alignment, not his personal ruling on every oath.
-/
namespace Talmud.LandOathOneWay
open Catalog

def test (v : Person) (b l : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((l → b))

theorem criterion (b l : Prop) (q : test «rabbi-eliezer-b-hyrcanus» b l) (h : ¬b) :
    ¬l ∧ ¬test «rabbi-eliezer-b-hyrcanus» b True := by
  simp [test] at * <;> grind

theorem boundary (b : Prop) :
    test «rabbi-eliezer-b-hyrcanus» b False ∧ test «rabbi-eliezer-b-hyrcanus» (¬b) False ∧ ¬(test «rabbi-eliezer-b-hyrcanus» b True ∧ test «rabbi-eliezer-b-hyrcanus» (¬b) True) := by
  simp [test] at * <;> grind

end Talmud.LandOathOneWay
