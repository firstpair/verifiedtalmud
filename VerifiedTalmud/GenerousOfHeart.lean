import VerifiedTalmud.Catalog
/-! 26b:15–20. Asked. Generous heart. -/
namespace Talmud.GenerousOfHeart
open Catalog

def paragraph15 : List String := ["מיתיבי", "(דברים", "כג,", "כד)", "מוצא", "שפתיך", "תשמור", "ועשית", "אין", "לי", "אלא", "שהוציא", "בשפתיו", "גמר", "בלבו", "מנין", "ת\"ל", "(שמות", "לה,", "ה)", "כל", "נדיב", "לב"]
def paragraph16 : List String := ["שאני", "התם", "דכתיב", "כל", "נדיב", "לב"]
def paragraph17 : List String := ["וניגמר", "מינה"]
def paragraph18 : List String := ["משום", "דהוו", "תרומה", "וקדשים", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]
def paragraph19 : List String := ["הניחא", "למ\"ד", "אין", "מלמדין", "אלא", "למ\"ד", "מלמדין", "מאי", "איכא", "למימר"]
def paragraph20 : List String := ["הוו", "חולין", "וקדשים", "וחולין", "מקדשים", "לא", "גמרינן:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev heart5520 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 3 = ["גמר", "בלבו", "מנין"]) ∧
    (heart5520 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["שאני", "התם", "דכתיב", "כל", "נדיב", "לב"]) ∧
    (heart5520 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GenerousOfHeart
