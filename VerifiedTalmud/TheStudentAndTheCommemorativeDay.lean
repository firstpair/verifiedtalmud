import VerifiedTalmud.Catalog
/-! 10b:1–2. The opening completes the interruption rule on 10a. Neither qualification overrides a listed commemorative day. The student who can answer in the material studied is included even without the qualification for communal leadership. -/
namespace Talmud.TheStudentAndTheCommemorativeDay
open Catalog

def paragraph1 : List String := ["ובימים", "טובים", "הכתובין", "במגילת", "תענית"]
def paragraph2 : List String := ["תנו", "רבנן", "אל", "יאמר", "אדם", "תלמיד", "אני", "איני", "ראוי", "להיות", "יחיד", "אלא", "כל", "תלמידי", "חכמים", "יחידים", "אי", "זהו", "יחיד", "ואיזהו", "תלמיד", "יחיד", "כל", "שראוי", "למנותו", "פרנס", "על", "הצבור", "תלמיד", "כל", "ששואלין", "אותו", "דבר", "הלכה", "בלמודו", "ואומר", "ואפילו", "במסכת", "דכלה"]

def words : List String := paragraph1 ++ paragraph2
abbrev individual485 (leader student holiday : Bool) := (leader || student) && !holiday

theorem textualCase (l s : Bool) :
    ((words.drop 0).take 5 = ["ובימים", "טובים", "הכתובין", "במגילת", "תענית"]) ∧
    (individual485 l s true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 16).take 5 = ["אלא", "כל", "תלמידי", "חכמים", "יחידים"] ∧
     (words.drop 26).take 7 = ["יחיד", "כל", "שראוי", "למנותו", "פרנס", "על", "הצבור"] ∧
     (words.drop 33).take 11 = ["תלמיד", "כל", "ששואלין", "אותו", "דבר", "הלכה", "בלמודו", "ואומר", "ואפילו", "במסכת", "דכלה"]) ∧
    (individual485 false s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheStudentAndTheCommemorativeDay
