import VerifiedTalmud.Catalog
/-! 120b:2–3. Rav Ashi explains Rabbi Yosei’s “dozed”: asleep and not asleep, awake and not awake, answering when called and remembering when reminded. The first flag marks answering when called, the second recalling what happened when reminded; only both together count as dozing. Abaye, sitting before Rabba, asked whether the Master was sleeping; Rabba answered that he was only dozing, which by the mishna still allows eating. The function maps the questioner to the teacher he asked. -/
namespace Talmud.DozingAtThePaschalMeal
open Catalog

def paragraph2 : List String := ["גמ׳", "ר'", "יוסי", "אומר", "נתנמנמו", "יאכלו", "נרדמו", "לא", "יאכלו", "ה\"ד", "נתנמנם", "אמר", "רב", "אשי", "נים", "ולא", "נים", "תיר", "ולא", "תיר", "כגון", "דקרי", "ליה", "ועני", "ולא", "ידע", "לאהדורי", "סברא", "וכי", "מדכרו", "ליה", "מדכר"]
def paragraph3 : List String := ["אביי", "הוה", "יתיב", "קמיה", "דרבה", "חזא", "דקא", "נמנם", "א\"ל", "מינם", "קא", "נאים", "מר", "א\"ל", "מינומי", "קא", "מנמנם", "ותנן", "נתנמנמו", "יאכלו", "נרדמו", "לא", "יאכלו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayEat (answers recalls : Bool) : Bool := answers && recalls
abbrev askedOfHisTeacher (p : Person) : Person := if p = «abaye» then «rabbah-b-nachmani» else p

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 12).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["יוסי", "אומר"]) else
  if p = «abaye» then decide ((words.drop 32).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 36).take 1 = ["דרבה"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 14).take 6 = ["נים", "ולא", "נים", "תיר", "ולא", "תיר"]) ∧
    (mayEat a r = true ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 46).take 3 = ["מינומי", "קא", "מנמנם"]) ∧
    (askedOfHisTeacher «abaye» = «rabbah-b-nachmani» ∧ mayEat true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DozingAtThePaschalMeal
