import VerifiedTalmud.Catalog
/-! 117a:13. The flags mark the joy of a mitzva and sadness. It rests only from the joy of a mitzva, not from sadness. The flags mark laziness and levity. Either one excludes the Presence; the model marks the setting as excluded when either holds. -/
namespace Talmud.PresenceRestsFromJoyOfMitzva
open Catalog

def words : List String := ["ללמדך", "שאין", "השכינה", "שורה", "לא", "מתוך", "עצלות", "ולא", "מתוך", "עצבות", "ולא", "מתוך", "שחוק", "ולא", "מתוך", "קלות", "ראש", "ולא", "מתוך", "דברים", "בטלים", "אלא", "מתוך", "דבר", "שמחה", "של", "מצוה", "שנאמר", "(מלכים", "ב", "ג,", "טו)", "ועתה", "קחו", "לי", "מנגן", "והיה", "כנגן", "המנגן", "ותהי", "עליו", "יד", "ה'"]

abbrev presenceRests (joyOfMitzva sadness : Bool) := joyOfMitzva && !sadness
abbrev excluded (laziness levity : Bool) := laziness || levity

theorem textualCase (j : Bool) :
    ((words.drop 21).take 6 = ["אלא", "מתוך", "דבר", "שמחה", "של", "מצוה"]) ∧
    (presenceRests true false = true ∧ presenceRests j true = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (l v : Bool) :
    ((words.drop 10).take 7 = ["ולא", "מתוך", "שחוק", "ולא", "מתוך", "קלות", "ראש"]) ∧
    (excluded l true = true ∧ excluded true v = true ∧ excluded false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> decide

end Talmud.PresenceRestsFromJoyOfMitzva
