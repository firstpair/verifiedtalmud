import VerifiedTalmud.Catalog
/-! 26a:3–4. Model the particular objection about procreation. Follow the tannaitic identification of Elazar. The short name has no patronymic here. An alternative means the possibility described by the speaker. In the final case the prior family removes this obstacle. The text gives a disjunction concerning the ritual and the marriage contract. Removing the obstacle alone leaves that choice unresolved. -/
namespace Talmud.ASecondMarriageAsAnAlternative
open Catalog

def paragraph3 : List String := ["והרובא", "שנשא", "עקרה", "וזקינה", "ואין", "לו", "אשה", "ובנים", "מעיקרא", "לא", "שותה", "ולא", "נוטלת", "כתובה", "ר'", "אלעזר", "אומר", "יכול", "הוא", "לישא", "אחרת", "ולפרות", "ולרבות", "הימנה"]
def paragraph4 : List String := ["אבל", "המקנא", "לארוסתו", "ולשומרת", "יבם", "שלו", "ומשכנסה", "נסתרה", "או", "שותה", "או", "לא", "נוטלת", "כתובה", "מעוברת", "ומינקת", "עצמו", "או", "שותה", "או", "לא", "נוטלת", "כתובתה", "הרובא", "שנשא", "עקרה", "וזקינה", "ויש", "לו", "אשה", "ובנים", "או", "שותה", "או", "לא", "נוטלת", "כתובה"]

def words : List String := paragraph3 ++ paragraph4
abbrev route1896 (prior alternative : Bool) := prior || alternative

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 14).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 4).take 5 = ["ואין", "לו", "אשה", "ובנים", "מעיקרא"] ∧
     (words.drop 17).take 7 = ["יכול", "הוא", "לישא", "אחרת", "ולפרות", "ולרבות", "הימנה"]) ∧
    (route1896 p a ≠ route1896 p false ↔ p = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 47).take 8 = ["הרובא", "שנשא", "עקרה", "וזקינה", "ויש", "לו", "אשה", "ובנים"] ∧
     (words.drop 51).take 10 = ["ויש", "לו", "אשה", "ובנים", "או", "שותה", "או", "לא", "נוטלת", "כתובה"]) ∧
    ((route1896 p true = true ∧ route1896 p false = true) ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ASecondMarriageAsAnAlternative
