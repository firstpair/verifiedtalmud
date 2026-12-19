import VerifiedTalmud.Catalog
/-! 7b:8–15. Advocate. For Pesach. -/
namespace Talmud.SinOfferingAdvocate
open Catalog

def paragraph8 : List String := ["(חטא\"ת", "ע\"ל", "מ\"י", "מכפ\"ר", "עול\"ה", "לאח\"ר", "דורו\"ן", "סימ\"ן)"]
def paragraph9 : List String := ["תניא", "נמי", "הכי", "א\"ר", "שמעון", "חטאת", "למה", "באה", "למה", "באה", "לכפר", "אלא", "למה", "באה", "לפני", "עולה", "לפרקליט", "שנכנס", "[ריצה", "פרקליט", "נכנס]", "דורון", "אחריו:"]
def paragraph10 : List String := ["חוץ", "מן", "הפסח", "והחטאת", "כו':", "פסח", "מנלן"]
def paragraph11 : List String := ["דכתיב", "(דברים", "טז,", "א)", "שמור", "את", "חדש", "האביב", "ועשית", "פסח", "שיהו", "כל", "עשיותיו", "לשם", "פסח"]
def paragraph12 : List String := ["אשכחן", "שינוי", "קודש", "שינוי", "בעלים", "מנלן"]
def paragraph13 : List String := ["דכתיב", "(שמות", "יב,", "כז)", "ואמרתם", "זבח", "פסח", "הוא", "שתהא", "זביחה", "לשם", "פסח", "אם", "אינו", "ענין", "לשינוי", "קודש", "תניהו", "ענין", "לשינוי", "בעלים"]
def paragraph14 : List String := ["אשכחן", "למצוה", "לעכב", "מנלן"]
def paragraph15 : List String := ["אמר", "קרא", "(דברים", "טז,", "ב)", "וזבחת", "פסח", "לה'", "אלהיך", "וגו'"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev advocate5468 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["א\"ר", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 2 = ["לפרקליט", "שנכנס"]) ∧
    (advocate5468 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 6 = ["שמור", "את", "חדש", "האביב", "ועשית", "פסח"]) ∧
    (advocate5468 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingAdvocate
