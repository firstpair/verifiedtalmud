import VerifiedTalmud.Catalog
/-! 43b:9. One who stirs it; the flag says whether it is stirred. So it will not congeal. -/
namespace Talmud.StirringTheBlood
open Catalog

def words : List String := ["מתני׳", "שחטו", "וקבל", "במזרק", "את", "דמו", "ונותנו", "למי", "שהוא", "ממרס", "בו", "על", "הרובד", "הרביעי", "שבהיכל", "כדי", "שלא", "יקרוש", "נטל", "מחתה", "ועלה", "לראש", "המזבח", "ופנה", "גחלים", "אילך", "ואילך", "וחותה", "מן", "המעוכלות", "הפנימיות", "וירד", "והניחה", "על", "הרובד", "הרביעי", "שבעזרה"]

abbrev stirred2800 (stirring : Bool) : Bool := stirring

theorem textualCase  :
    ((words.drop 6).take 9 = ["ונותנו", "למי", "שהוא", "ממרס", "בו", "על", "הרובד", "הרביעי", "שבהיכל"]) ∧
    (stirred2800 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["כדי", "שלא", "יקרוש"]) ∧
    (stirred2800 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StirringTheBlood
