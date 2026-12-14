import VerifiedTalmud.Catalog
/-! 6b:1–4. The flags record that the halakha had been decided against him and that the circumstances are pressing. Ulla reports that the ḥaverim in the Galilee kept that standard. -/
namespace Talmud.RelyingOnRabbiEliezer
open Catalog

def paragraph1 : List String := ["בשעת", "הדחק", "והוינן", "בה", "מאי", "לאחר", "שנזכר", "אילימא", "לאחר", "שנזכר", "דאין", "הלכה", "כרבי", "אליעזר", "אלא", "כרבנן", "בשעת", "הדחק", "היכי", "עביד", "כותיה"]
def paragraph2 : List String := ["אלא", "(לאו)", "דלא", "איתמר", "הלכתא", "לא", "כמר", "ולא", "כמר", "וכיון", "שנזכר", "דלאו", "יחיד", "פליג", "עליה", "אלא", "רבים", "פליגי", "עליה", "אמר", "כדי", "הוא", "רבי", "אליעזר", "לסמוך", "עליו", "בשעת", "הדחק"]
def paragraph3 : List String := ["אי", "אמרת", "בשלמא", "לתרומה", "היינו", "דהואי", "תרומה", "בימי", "רבי", "אלא", "אי", "אמרת", "לקדש", "קדש", "בימי", "רבי", "מי", "הואי"]
def paragraph4 : List String := ["כדעולא", "דאמר", "עולא", "חבריא", "מדכן", "בגלילא", "הכא", "נמי", "בימי", "רבי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayRely (decidedAgainst pressing : Bool) := !decidedAgainst && pressing
abbrev sacredPurityKept (templeStands haverimPurify : Bool) := templeStands || haverimPurify

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 41).take 5 = ["כדי", "הוא", "רבי", "אליעזר", "לסמוך"]) else
  if p = «rabi» then decide ((words.drop 55).take 3 = ["תרומה", "בימי", "רבי"]) else
  if p = «ulla» then decide ((words.drop 67).take 3 = ["כדעולא", "דאמר", "עולא"]) else
  false

theorem textualCase (d p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 41).take 8 = ["כדי", "הוא", "רבי", "אליעזר", "לסמוך", "עליו", "בשעת", "הדחק"]) ∧
    (mayRely d p = true ↔ d = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 70).take 3 = ["חבריא", "מדכן", "בגלילא"]) ∧
    (sacredPurityKept false h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RelyingOnRabbiEliezer
