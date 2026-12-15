import VerifiedTalmud.Catalog
/-! 132b:3–6. The first flag says the obstacle is a leprous mark, the second that the circumcision is on its proper day. A Festival is overridden only on time. Always: the flesh is cut even with a leprous mark, on time or not, as the verse “flesh” teaches. Rava then analyses the tanna’s “or perhaps”. -/
namespace Talmud.CircumcisionCutsThroughLeprosy
open Catalog

def paragraph3 : List String := ["תנו", "רבנן", "מילה", "דוחה", "את", "הצרעת", "בין", "בזמנה", "בין", "שלא", "בזמנה", "יום", "טוב", "אינה", "דוחה", "אלא", "בזמנה", "בלבד"]
def paragraph4 : List String := ["מנהני", "מילי", "דתנו", "רבנן", "(ויקרא", "יב,", "ג)", "ימול", "בשר", "ערלתו", "ואע\"פ", "שיש", "שם", "בהרת", "יקוץ", "ומה", "אני", "מקיים", "(דברים", "כד,", "ח)", "השמר", "בנגע", "הצרעת", "בשאר", "מקומות", "חוץ", "ממילה"]
def paragraph5 : List String := ["או", "אינו", "אלא", "אפילו", "מילה", "ומה", "אני", "מקיים", "ימול", "בשר", "ערלתו", "בזמן", "שאין", "בה", "בהרת", "ת\"ל", "בשר", "ואע\"פ", "שיש", "שם", "בהרת"]
def paragraph6 : List String := ["אמר", "רבא", "האי", "תנא", "מעיקרא", "מאי", "ניחא", "ליה", "ולבסוף", "מאי", "קשיא", "ליה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev circumcisionOverrides (obstacleIsLeprosy onTime : Bool) : Bool := obstacleIsLeprosy || onTime

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 67).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 7 = ["יום", "טוב", "אינה", "דוחה", "אלא", "בזמנה", "בלבד"]) ∧
    (circumcisionOverrides false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 5 = ["ואע\"פ", "שיש", "שם", "בהרת", "יקוץ"]) ∧
    (circumcisionOverrides true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CircumcisionCutsThroughLeprosy
