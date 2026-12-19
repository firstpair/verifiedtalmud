import VerifiedTalmud.Catalog
/-! 103a:10–11. Must provide. Gone. -/
namespace Talmud.CollapsedRentedHouse
open Catalog

def paragraph10 : List String := ["מתני׳", "המשכיר", "בית", "לחבירו", "ונפל", "חייב", "להעמיד", "לו", "בית", "היה", "קטן", "לא", "יעשנו", "גדול", "גדול", "לא", "יעשנו", "קטן", "אחד", "לא", "יעשנו", "שנים", "שנים", "לא", "יעשנו", "אחד", "לא", "יפחות", "מן", "החלונות", "ולא", "יוסיף", "עליהם", "אלא", "מדעת", "שניהם:"]
def paragraph11 : List String := ["גמ׳", "היכי", "דמי", "אי", "דאמר", "ליה", "בית", "זה", "נפל", "אזל", "ליה", "אי", "דאמר", "ליה", "בית", "סתם", "אחד", "אמאי", "לא", "יעשנו", "שנים", "קטן", "אמאי", "לא", "יעשנו", "גדול"]

def words : List String := paragraph10 ++ paragraph11
abbrev rebuild4823 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 8 = ["המשכיר", "בית", "לחבירו", "ונפל", "חייב", "להעמיד", "לו", "בית"]) ∧
    (rebuild4823 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 8 = ["אי", "דאמר", "ליה", "בית", "זה", "נפל", "אזל", "ליה"]) ∧
    (rebuild4823 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollapsedRentedHouse
