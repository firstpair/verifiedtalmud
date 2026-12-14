import VerifiedTalmud.Catalog
/-! 99a:18–21. Assume a needed object and the prescribed head-and-majority movement represented by one flag. Compare the ordinary case with the proposed extension to a carmelit. Under Rava’s objection, changing only the domain matters exactly when the movement condition is unsatisfied. -/
namespace Talmud.AbayeCarmelitExtension
open Catalog

def paragraph18 : List String := ["מתני׳", "לא", "יעמוד", "אדם", "ברה\"י", "וישתה", "ברה\"ר", "ברה\"ר", "וישתה", "ברה\"י", "אלא", "אם", "כן", "הכניס", "ראשו", "ורובו", "למקום", "שהוא", "שותה", "וכן", "בגת:"]
def paragraph19 : List String := ["גמ׳", "רישא", "רבנן", "וסיפא", "רבי", "מאיר"]
def paragraph20 : List String := ["אמר", "רב", "יוסף", "בחפיצין", "שצריכין", "לו", "ודברי", "הכל"]
def paragraph21 : List String := ["איבעיא", "להו", "כרמלית", "מאי", "אמר", "אביי", "היא", "היא", "אמר", "רבא", "היא", "גופא", "גזירה", "ואנן", "ניקום", "ונגזור", "גזירה", "לגזירה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
def restriction (p : Person) (carmelit moved : Bool) := !moved && (!carmelit || decide (p = «abaye»))

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 29).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 40).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 44).take 1 = ["רבא"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 6 = ["אלא", "אם", "כן", "הכניס", "ראשו", "ורובו"] ∧
     (words.drop 27).take 6 = ["אמר", "רב", "יוסף", "בחפיצין", "שצריכין", "לו"] ∧
     (words.drop 39).take 4 = ["אמר", "אביי", "היא", "היא"]) ∧
    (restriction «abaye» c m ≠ restriction «rava» c m ↔ c = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 10 = ["אמר", "רבא", "היא", "גופא", "גזירה", "ואנן", "ניקום", "ונגזור", "גזירה", "לגזירה"]) ∧
    (restriction «rava» false m ≠ restriction «rava» true m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AbayeCarmelitExtension
