import VerifiedTalmud.Catalog
/-! 62a:14–15. The verse calls the Sages kings; the second flag marks a Sage, which suffices for the doubled greeting. The verse doubles “peace” for a king: twice, against once for anyone else. -/
namespace Talmud.DoubledGreetingForSagesAsKings
open Catalog

def paragraph14 : List String := ["רב", "הונא", "ורב", "חסדא", "הוו", "יתבי", "חליף", "ואזיל", "גניבא", "א\"ל", "חד", "לחבריה", "ניקום", "מקמיה", "דבר", "אוריין", "הוא", "אמר", "לו", "ומקמי", "פלגאה", "ניקום", "אדהכי", "אתא", "איהו", "לגבייהו", "אמר", "להו", "שלמא", "עלייכו", "מלכי", "שלמא", "עלייכו", "מלכי", "אמרו", "ליה", "מנא", "לך", "דרבנן", "איקרו", "מלכים", "אמר", "להו", "דכתיב", "(משלי", "ח,", "טו)", "בי", "מלכים", "ימלוכו", "וגו'"]
def paragraph15 : List String := ["אמרו", "ליה", "ומנא", "לך", "דכפלינן", "שלמא", "למלכי", "אמר", "להו", "דאמר", "רב", "יהודה", "אמר", "רב", "מנין", "שכופלין", "שלום", "למלך", "שנאמר", "(דברי", "הימים", "א", "יב,", "יט)", "ורוח", "לבשה", "את", "עמשי", "ראש", "השלישים", "וגו'"]

def words : List String := paragraph14 ++ paragraph15
abbrev doubleGreeting (isKing isSage : Bool) := isKing || isSage
abbrev greetingCount (king : Bool) : Nat := if king then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["רב", "הונא", "ורב", "חסדא"]) else
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["ורב", "חסדא"]) else
  if p = «geniva» then decide ((words.drop 8).take 1 = ["גניבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 60).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 62).take 3 = ["יהודה", "אמר", "רב"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «geniva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 3 = ["דרבנן", "איקרו", "מלכים"]) ∧
    (doubleGreeting k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «geniva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 65).take 4 = ["מנין", "שכופלין", "שלום", "למלך"]) ∧
    (greetingCount true = 2 * greetingCount false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubledGreetingForSagesAsKings
