import VerifiedTalmud.Catalog
/-! 89a:9–11. For Shmuel the mishna fits a place where no contract is written; for Rav, even if she cannot collect the main sum, she should collect the addition. The flags mark Rav’s view and the main sum being barred. There are no witnesses to the divorce, so the husband is believed with a migo since he could say he never divorced her; the flags mark the absence of divorce witnesses and his ability to deny. -/
namespace Talmud.AdditionDespiteTheBillOfDivorce
open Catalog

def paragraph9 : List String := ["בשלמא", "לשמואל", "מוקי", "לה", "במקום", "שאין", "כותבין", "ואמר", "כתבתי", "דאמרי'", "ליה", "אייתי", "ראיה", "ואי", "לא", "מייתי", "ראיה", "אמרינן", "ליה", "זיל", "פרעיה"]
def paragraph10 : List String := ["אלא", "לרב", "נהי", "דעיקר", "לא", "גביא", "תוספת", "מיהא", "תיגבי"]
def paragraph11 : List String := ["אמר", "רב", "יוסף", "הכא", "במאי", "עסקינן", "כשאין", "שם", "עדי", "גירושין", "מיגו", "דיכול", "למימר", "לא", "גירשתיה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev additionDue (ravView mainBlocked : Bool) : Bool := ravView && mainBlocked
abbrev believed (noWitnesses couldDeny : Bool) : Bool := noWitnesses && couldDeny

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["בשלמא", "לשמואל"]) else
  if p = «rav» then decide ((words.drop 21).take 2 = ["אלא", "לרב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 23).take 7 = ["נהי", "דעיקר", "לא", "גביא", "תוספת", "מיהא", "תיגבי"]) ∧
    (additionDue true true = true ∧ additionDue false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 36).take 4 = ["כשאין", "שם", "עדי", "גירושין"]) ∧
    (believed true true = true ∧ believed false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AdditionDespiteTheBillOfDivorce
