import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 25b:11-13. Rabbi Hiyya bar Abba transmits Rabbi Yohanan’s location of the dispute in an unsuccessful search.
MODEL: Compare the cited impurity analogy after an unsuccessful search. The Rabbis’ endpoint is bedrock or undisturbed soil, against persistence of the presumption until discovery. Evaluate divergence only.
-/
namespace Talmud.FruitlessInspection
open Catalog

def test (v w : Person) (n b r : Prop) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (n ∧ (b ∨ r))

theorem criterion (n b r : Prop) :
    (test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» n b r ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» n False r) ↔ n ∧ b ∧ ¬r := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (n b r : Prop) (q : test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» n b r) :
    (test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» n b False ∧ test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» n False r ↔ b ∧ r) ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» False b r := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FruitlessInspection
