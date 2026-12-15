import VerifiedTalmud.Catalog
/-! 13b:6–7. The flags say she was taken captive and that she is pregnant. For the captive there are witnesses; for the one who only secluded herself there are none, unless her pregnancy shows. The first flag says most gentiles are licentious, the second that she secluded herself. There is no guardian against sexual sin, so seclusion alone raises the suspicion. -/
namespace Talmud.WitnessesForTheSpeakingWoman
open Catalog

def paragraph6 : List String := ["אמרו", "לו", "אבל", "ומה", "הפרש", "יש", "בין", "זו", "לזו", "לזו", "יש", "עדים", "ולזו", "אין", "לה", "עדים"]
def paragraph7 : List String := ["אמר", "להם", "אף", "לזו", "יש", "עדים", "שהרי", "כריסה", "בין", "שיניה", "אמרו", "לו", "רוב", "עובדי", "כוכבים", "פרוצים", "בעריות", "הם", "אמר", "להן", "אין", "אפוטרופוס", "לעריות"]

def words : List String := paragraph6 ++ paragraph7
abbrev hasWitnesses (captive pregnant : Bool) : Bool := captive || pregnant
abbrev suspect (majorityLicentious secluded : Bool) : Bool := majorityLicentious || secluded

theorem textualCase  :
    ((words.drop 9).take 7 = ["לזו", "יש", "עדים", "ולזו", "אין", "לה", "עדים"]) ∧
    (hasWitnesses true false = true ∧ hasWitnesses false false = false ∧ hasWitnesses false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 36).take 3 = ["אין", "אפוטרופוס", "לעריות"]) ∧
    (suspect m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WitnessesForTheSpeakingWoman
