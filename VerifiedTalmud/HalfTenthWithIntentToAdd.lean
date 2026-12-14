import VerifiedTalmud.Catalog
/-! 8a:11–13. The first flag selects Rabbi Yoḥanan’s view; the second marks the intent to add. Without intent to add, half a tenth is not sanctified. -/
namespace Talmud.HalfTenthWithIntentToAdd
open Catalog

def paragraph11 : List String := ["ומי", "א\"ר", "יוחנן", "הכי", "והא", "איתמר", "הפריש", "חצי", "עשרון", "ודעתו", "להוסיף", "רב", "אמר", "אינו", "קדוש", "ור'", "יוחנן", "אמר", "קדוש", "ואם", "איתא", "לילף", "מחביתין"]
def paragraph12 : List String := ["וכי", "תימא", "ר'", "יוחנן", "מילתא", "ממילתא", "לא", "יליף", "והאמר", "רבי", "יוחנן", "שלמים", "ששחטן", "בהיכל", "כשירין", "דכתיב", "(ויקרא", "ג,", "ב)", "ושחטו", "פתח", "אהל", "מועד", "שלא", "יהא", "טפל", "חמור", "מעיקר"]
def paragraph13 : List String := ["דעתו", "להוסיף", "שאני", "דתניא", "(במדבר", "ז,", "יג)", "מלאים", "אין", "מלאים", "אלא", "שלמים", "(כלומר", "שאינו", "קדוש", "עד", "שיהא", "עשרון", "שלם)", "ואמר", "רבי", "יוסי", "אימתי", "בזמן", "שאין", "דעתו", "להוסיף", "אבל", "בזמן", "שדעתו", "להוסיף", "ראשון", "ראשון", "קדוש"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev sanctified (yochananView intendsToAdd : Bool) : Bool := yochananView && intendsToAdd

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 1 = ["רב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 72).take 1 = ["יוסי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 8 = ["רב", "אמר", "אינו", "קדוש", "ור'", "יוחנן", "אמר", "קדוש"]) ∧
    (sanctified y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 73).take 5 = ["אימתי", "בזמן", "שאין", "דעתו", "להוסיף"]) ∧
    (sanctified y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.HalfTenthWithIntentToAdd
