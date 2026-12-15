import VerifiedTalmud.Catalog
/-! 18b:1–3. The mishna teaches that any court document found is returned. The first flag is that two people of that name are known; the second that it is a court document. The concern applies only when two men called Yosef ben Shimon are known; otherwise the document is returned. The first flag is that two of that name are known; the second that it is a court document. -/
namespace Talmud.RabbahSentOutByRavHisda
open Catalog

def paragraph1 : List String := ["חיישינן", "לשני", "שוירי", "וא\"ל", "רב", "חסדא", "לרבה", "פוק", "עיין", "בה", "דלאורתא", "בעי", "מינך", "רב", "הונא", "נפק", "דק", "ואשכח", "דתנן", "כל", "מעשה", "ב\"ד", "הרי", "זה", "יחזיר"]
def paragraph2 : List String := ["והא", "בי", "דינא", "דרב", "הונא", "דכי", "מקום", "שהשיירות", "מצויות", "דמי", "וקא", "פשיט", "רבה", "דיחזיר", "אלמא", "אי", "הוחזקו", "שני", "יוסף", "בן", "שמעון", "אין", "אי", "לא", "לא"]
def paragraph3 : List String := ["עבד", "רבה", "עובדא", "(בההוא", "גיטא", "דאשתכח)", "בי", "כיתנא", "דפומבדיתא", "כשמעתיה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev returnDocument (twoOfSameName : Bool) (courtAction : Bool) : Bool := courtAction || !twoOfSameName

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 1 = ["לרבה"]) else
  if p = «rav-huna» then decide ((words.drop 13).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 18).take 7 = ["דתנן", "כל", "מעשה", "ב\"ד", "הרי", "זה", "יחזיר"]) ∧
    (returnDocument t true = true ∧ returnDocument true false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 39).take 11 = ["אלמא", "אי", "הוחזקו", "שני", "יוסף", "בן", "שמעון", "אין", "אי", "לא", "לא"]) ∧
    (returnDocument false c = true ∧ returnDocument true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RabbahSentOutByRavHisda
