import VerifiedTalmud.Catalog
/-! 47a:15–17. The proposed uses of horn, bone and innards are all forbidden under this view. The separate wool question is outside this model. The text leaves the accompaniment case open. The model distinguishes an open question from a ruling that permits use. -/
namespace Talmud.InstrumentsFromWorshippedAnimal
open Catalog

def paragraph15 : List String := ["אין", "ה\"נ", "דלא", "הוה", "למיבעי", "ליה", "והאי", "דקא", "בעי", "ליה", "הא", "משום", "דאיכא", "מילי", "אחרנייתא", "צמרה", "מהו", "לתכלת", "קרניה", "מהו", "לחצוצרות", "שוקיה", "מהו", "לחלילין", "בני", "מעיה", "מהו", "לפארות"]
def paragraph16 : List String := ["אליבא", "דמ\"ד", "עיקר", "שירה", "בכלי", "לא", "תיבעי", "לך", "דודאי", "אסיר"]
def paragraph17 : List String := ["כי", "תיבעי", "לך", "אליבא", "דמ\"ד", "עיקר", "שירה", "בפה", "בסומי", "קלא", "בעלמא", "הוא", "ומייתינן", "או", "דלמא", "אפילו", "הכי", "אסיר", "תיקו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
inductive Part where
  | horn | thighBone | innards
  deriving DecidableEq
inductive Status where
  | forbidden | unresolved
  deriving DecidableEq
def proposedUse : Part → String
  | .horn => "trumpet"
  | .thighBone => "flute"
  | .innards => "strings"
def verdict (instrumentsEssential : Bool) (_ : Part) : Status :=
  if instrumentsEssential then .forbidden else .unresolved

theorem textualCase (p : Part) :
    ((words.drop 18).take 10 = ["קרניה", "מהו", "לחצוצרות", "שוקיה", "מהו", "לחלילין", "בני", "מעיה", "מהו", "לפארות"] ∧
     (words.drop 30).take 8 = ["עיקר", "שירה", "בכלי", "לא", "תיבעי", "לך", "דודאי", "אסיר"]) ∧
    (proposedUse .horn = "trumpet" ∧ proposedUse .thighBone = "flute" ∧ proposedUse .innards = "strings" ∧ verdict true p = .forbidden) := by
  refine ⟨by decide, ?_⟩
  simp [proposedUse, verdict]

theorem consequence (essential : Bool) (p : Part) :
    ((words.drop 43).take 3 = ["עיקר", "שירה", "בפה"] ∧
     (words.drop 51).take 6 = ["או", "דלמא", "אפילו", "הכי", "אסיר", "תיקו"]) ∧
    (verdict essential p = .unresolved ↔ essential = false) := by
  refine ⟨by decide, ?_⟩
  cases essential <;> simp [verdict]

end Talmud.InstrumentsFromWorshippedAnimal
