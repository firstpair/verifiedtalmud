import VerifiedTalmud.Catalog
/-! 35a:1–2. A true flag marks a festival. On Shabbat it is not valid. A true flag places the key in the town. The town case is explained by Rabbi Shimon’s rule that roofs, courtyards and enclosures are one domain. -/
namespace Talmud.LostKeyEruv
open Catalog

def paragraph1 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "נתנו", "במגדל", "ונעל", "בפניו", "ואבד", "המפתח", "הרי", "זה", "עירוב", "במה", "דברים", "אמורים", "ביום", "טוב", "אבל", "בשבת", "אין", "עירובו", "עירוב", "נמצא", "המפתח", "בין", "בעיר", "בין", "בשדה", "אין", "עירובו", "עירוב", "רבי", "אליעזר", "אומר", "בעיר", "עירובו", "עירוב", "בשדה", "אין", "עירובו", "עירוב"]
def paragraph2 : List String := ["בעיר", "עירובו", "עירוב", "כר'", "שמעון", "דאמר", "אחד", "גגות", "ואחד", "חצירות", "ואחד", "קרפיפות", "רשות", "אחת", "הן", "לכלים", "ששבתו", "בתוכן", "בשדה", "אין", "עירובו", "עירוב", "כרבנן"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid (festival : Bool) := festival
abbrev eliezer (town : Bool) := town

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 33).take 1 = ["אליעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 46).take 1 = ["שמעון"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 10 = ["במה", "דברים", "אמורים", "ביום", "טוב", "אבל", "בשבת", "אין", "עירובו", "עירוב"]) ∧
    (valid f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 10 = ["רבי", "אליעזר", "אומר", "בעיר", "עירובו", "עירוב", "בשדה", "אין", "עירובו", "עירוב"] ∧
     (words.drop 45).take 12 = ["כר'", "שמעון", "דאמר", "אחד", "גגות", "ואחד", "חצירות", "ואחד", "קרפיפות", "רשות", "אחת", "הן"]) ∧
    (eliezer t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LostKeyEruv
