import VerifiedTalmud.Catalog
/-! 5b:7. Isolate the suggested concern about drawing blood. Set aside the separate issue of making an opening. If blood itself is intended, attachment rather than pooling makes the difference on either approach to unintended acts. Under attachment, only the incidental case reaches the fork between Rabbi Yehuda and Rabbi Shimon. This is an intermediate question, before considering constructive and destructive acts. -/
namespace Talmud.TwoBranchesOfTheShabbatQuestion
open Catalog

def words : List String := ["איכא", "דאמרי", "ואם", "תימצי", "לומר", "דם", "חבורי", "מיחבר", "לדם", "הוא", "צריך", "ואסור", "או", "דלמא", "להנאת", "עצמו", "הוא", "צריך", "ושרי"]
def context5bp8 : List String := ["ואם", "תימצי", "לומר", "להנאת", "עצמו", "הוא", "צריך", "ודם", "ממילא", "קאתי", "הלכה", "כרבי", "יהודה", "או", "הלכה", "כר\"ש"]
def context5bp4 : List String := ["ואם", "תימצי", "לומר", "דם", "מיפקד", "פקיד", "לדם", "הוא", "צריך", "ושרי", "או", "דלמא", "לפתח", "הוא", "צריך", "ואסיר"]
def context5bp5 : List String := ["ואם", "תימצי", "לומר", "לדם", "הוא", "צריך", "ופתח", "ממילא", "קאתי", "הלכה", "כר\"ש", "דאמר", "דבר", "שאין", "מתכוין", "מותר", "או", "הלכה", "כרבי", "יהודה", "דאמר", "דבר", "שאין", "מתכוין", "אסור"]
def context5bp9 : List String := ["ואם", "תימצי", "לומר", "הלכה", "כר'", "יהודה", "מקלקל", "בחבורה", "או", "מתקן", "בחבורה", "הוא"]


def concern (attached intendsBlood strict : Bool) :=
  attached && (intendsBlood || strict)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context5bp8.drop 11).take 2 = ["כרבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((context5bp8.drop 15).take 1 = ["כר\"ש"]) else
  false

theorem premise (a s : Bool) :
    ((context5bp4.drop 4).take 6 = ["מיפקד", "פקיד", "לדם", "הוא", "צריך", "ושרי"] ∧
     (words.drop 5).take 7 = ["דם", "חבורי", "מיחבר", "לדם", "הוא", "צריך", "ואסור"]) ∧
    (concern a true s ≠ concern false true s ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem nextFork (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context5bp5.drop 12).take 4 = ["דבר", "שאין", "מתכוין", "מותר"] ∧
     (context5bp8.drop 3).take 7 = ["להנאת", "עצמו", "הוא", "צריך", "ודם", "ממילא", "קאתי"] ∧
     (context5bp9.drop 6).take 5 = ["מקלקל", "בחבורה", "או", "מתקן", "בחבורה"] ∧
     (words.drop 12).take 7 = ["או", "דלמא", "להנאת", "עצמו", "הוא", "צריך", "ושרי"]) ∧
    (concern true i true ≠ concern true i false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoBranchesOfTheShabbatQuestion
