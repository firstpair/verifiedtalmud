import VerifiedTalmud.Catalog
/-! 127a:1–4. The text imagines a mouse partly of earth. In that example classification by name includes it and a breeding requirement would exclude it. This models the ancient hypothetical. On a named mouse the tests diverge precisely when reproduction is absent. The baraita reads the additional phrase as including the disputed case. -/
namespace Talmud.TwoWaysToCompareTheMouseAndWeasel
open Catalog

def paragraph1 : List String := ["ת\"ל", "(ויקרא", "יא,", "כט)", "השורץ", "כל", "מקום", "ששורץ"]
def paragraph2 : List String := ["או", "אינו", "אלא", "השורץ", "(יכול)", "כל", "המשריץ", "יטמא", "שאין", "משריץ", "לא", "יטמא", "אוציא", "עכבר", "שחציו", "בשר", "וחציו", "אדמה", "שאין", "פרה", "ורבה"]
def paragraph3 : List String := ["ודין", "הוא", "טימא", "בחולדה", "וטימא", "בעכבר", "מה", "חולדה", "כל", "ששמה", "חולדה", "אף", "עכבר", "כל", "ששמו", "עכבר", "אביא", "עכבר", "שחציו", "בשר", "וחציו", "אדמה"]
def paragraph4 : List String := ["או", "כלך", "לדרך", "זו", "מה", "חולדה", "פרה", "ורבה", "אף", "עכבר", "פרה", "ורבה", "ת\"ל", "(ויקרא", "יא,", "כט)", "בשרץ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev tests325 (named breeds : Bool) := (named, named && breeds)

theorem textualCase  :
    ((words.drop 20).take 9 = ["אוציא", "עכבר", "שחציו", "בשר", "וחציו", "אדמה", "שאין", "פרה", "ורבה"] ∧
     (words.drop 40).take 5 = ["אף", "עכבר", "כל", "ששמו", "עכבר"]) ∧
    (tests325 true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 55).take 8 = ["מה", "חולדה", "פרה", "ורבה", "אף", "עכבר", "פרה", "ורבה"] ∧
     (words.drop 67).take 1 = ["בשרץ"]) ∧
    ((tests325 true b).1 ≠ (tests325 true b).2 ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoWaysToCompareTheMouseAndWeasel
