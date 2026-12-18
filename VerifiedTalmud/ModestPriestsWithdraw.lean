import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 53a:9–10. The modest withdraw their hands and the gluttons take; one who snatched his own share and his fellow’s was called son of a grasper until his death. Rabba bar Rav Sheila cites a verse from Psalms and Rabba one from Isaiah. Rabba is taken as Rabba bar Naḥmani. -/
namespace Talmud.ModestPriestsWithdraw
open Catalog

def paragraph9 : List String := ["אמר", "רבא", "וכרב", "מי", "לא", "תניא", "והתניא", "הצנועים", "מושכין", "את", "ידיהם", "והגרגרנים", "חולקים", "מאי", "חולקים", "חוטפים", "כדקתני", "סיפא", "מעשה", "באחד", "שחטף", "חלקו", "וחלק", "חברו", "והיו", "קוראין", "אותו", "בן", "חמצן", "עד", "יום", "מותו"]
def paragraph10 : List String := ["אמר", "רבה", "בר", "רב", "שילא", "מאי", "קראה", "(תהלים", "עא,", "ד)", "אלהי", "פלטני", "מיד", "רשע", "מכף", "מעול", "וחומץ", "רבה", "אמר", "מהכא", "(ישעיהו", "א,", "יז)", "למדו", "היטב", "דרשו", "משפט", "אשרו", "חמוץ"]

def words : List String := paragraph9 ++ paragraph10
abbrev takesShare (modest glutton : Bool) := glutton && !modest

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "וכרב"]) else
  if p = «rabba-bar-sheila» then decide ((words.drop 33).take 4 = ["רבה", "בר", "רב", "שילא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 49).take 3 = ["רבה", "אמר", "מהכא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav» then decide ((paragraph9.drop 2).take 1 = ["וכרב"]) else
  false

theorem textualCase (m : Bool) :
    (participant «rav» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 6 = ["הצנועים", "מושכין", "את", "ידיהם", "והגרגרנים", "חולקים"]) ∧
    (takesShare m true = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Nat) :
    (participant «rav» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 46).take 3 = ["מכף", "מעול", "וחומץ"] ∧
     (words.drop 59).take 2 = ["אשרו", "חמוץ"]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ModestPriestsWithdraw
