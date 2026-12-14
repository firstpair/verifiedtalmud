import VerifiedTalmud.Catalog
/-! 27a:14. The flag marks a point that seems minor. His counsel is the same either way. The verse is cited as support. The model compares a minor and a major point. -/
namespace Talmud.SpeakBeforeTeacher
open Catalog

def words : List String := ["אמר", "רב", "פפא", "אפילו", "כי", "הא", "מילתא", "לימא", "איניש", "ולא", "נשתוק", "קמיה", "רביה", "משום", "שנאמר", "(משלי", "ל,", "לב)", "אם", "נבלת", "בהתנשא", "ואם", "זמות", "יד", "לפה"]

abbrev shouldSpeak (_minor : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 10 = ["אפילו", "כי", "הא", "מילתא", "לימא", "איניש", "ולא", "נשתוק", "קמיה", "רביה"]) ∧
    (shouldSpeak m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 7 = ["אם", "נבלת", "בהתנשא", "ואם", "זמות", "יד", "לפה"]) ∧
    (shouldSpeak a = shouldSpeak b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SpeakBeforeTeacher
