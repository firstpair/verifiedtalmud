import VerifiedTalmud.Catalog
/-! 25b:11–12. The first flag selects Rav’s view, the second marks an oath that could also be stated about the future. These oaths cannot, so the case depends on the dispute. A matter that has no future form carries no liability in the past. For Rav the Gemara must ask why the oath of testimony was set apart. -/
namespace Talmud.OathsThatCannotFaceForward
open Catalog

def paragraph11 : List String := ["ידעתי", "ולא", "ידעתי", "מחלוקת", "העדתי", "ולא", "העדתי", "מחלוקת"]
def paragraph12 : List String := ["בשלמא", "לשמואל", "דאמר", "מילתא", "דליתיה", "בלהבא", "לא", "מחייב", "עליה", "לשעבר", "להכי", "אפקה", "רחמנא", "לשבועת", "עדות", "מכלל", "שבועת", "ביטוי", "אלא", "לרב", "למאי", "הלכתא", "אפקה", "רחמנא"]

def words : List String := paragraph11 ++ paragraph12
abbrev liableForPast (rav invertible : Bool) := rav || invertible

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 2 = ["לשמואל", "דאמר"]) else
  if p = «rav» then decide ((words.drop 26).take 3 = ["אלא", "לרב", "למאי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["ידעתי", "ולא", "ידעתי", "מחלוקת"]) ∧
    (liableForPast true i = true ∧ liableForPast false false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 7 = ["מילתא", "דליתיה", "בלהבא", "לא", "מחייב", "עליה", "לשעבר"]) ∧
    (liableForPast false i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OathsThatCannotFaceForward
