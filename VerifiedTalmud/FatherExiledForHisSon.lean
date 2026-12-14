import VerifiedTalmud.Catalog
/-! 8b:8–10. The first flag marks a blow struck while teaching, which is a mitzva, the second an unintentional killing. The mishna: the father is exiled for the son and the son for the father. The flags are as above. A father who strikes his son while teaching is exempt even after the son has learned, so the mishna speaks of teaching a second craft, which is not a mitzva. -/
namespace Talmud.FatherExiledForHisSon
open Catalog

def paragraph8 : List String := ["מתני'", "האב", "גולה", "על", "ידי", "הבן", "והבן", "גולה", "ע\"י", "האב", "הכל", "גולין", "על", "ידי", "ישראל", "וישראל", "גולין", "על", "ידיהן", "חוץ", "מגר", "תושב", "וגר", "תושב", "אינו", "גולה", "אלא", "על", "ידי", "גר", "תושב:"]
def paragraph9 : List String := ["גמ'", "האב", "גולה", "ע\"י", "הבן", "והאמרת", "יצא", "האב", "המכה", "את", "בנו", "דגמיר", "והאמרת", "אע\"ג", "דגמיר", "מצוה", "קעביד", "בשוליא", "דנגרי"]
def paragraph10 : List String := ["שוליא", "דנגרי", "חיותא", "היא", "דלמדיה", "דגמיר", "אומנותא", "אחריתי:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev exiled (teachingMitzva unintentional : Bool) := unintentional && !teachingMitzva

theorem textualCase (t : Bool) :
    ((words.drop 1).take 7 = ["האב", "גולה", "על", "ידי", "הבן", "והבן", "גולה"]) ∧
    (exiled false true = true ∧ exiled t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (u : Bool) :
    ((words.drop 50).take 8 = ["שוליא", "דנגרי", "חיותא", "היא", "דלמדיה", "דגמיר", "אומנותא", "אחריתי:"]) ∧
    (exiled true u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.FatherExiledForHisSon
