import VerifiedTalmud.Catalog
/-! 4b:8–9. The first coordinate records the possible inference that the money is always hers. The exit verse addresses the father’s claim. The second coordinate records the possibility that she gives him the money and effects betrothal. Both inferences are blocked only with both verses. -/
namespace Talmud.TwoNecessaryVersesForBetrothalMoney
open Catalog

def paragraph8 : List String := ["ואיצטריך", "למיכתב", "ויצאה", "חנם", "ואיצטריך", "למיכתב", "כי", "יקח", "איש", "דאי", "כתב", "רחמנא", "כי", "יקח", "הוה", "אמינא", "קידושין", "דיהב", "לה", "בעל", "דידה", "הוו", "כתב", "רחמנא", "ויצאה", "חנם"]
def paragraph9 : List String := ["ואי", "כתב", "רחמנא", "ויצאה", "חנם", "הוה", "אמינא", "היכא", "דיהבה", "(ליה)", "איהי", "לדידיה", "וקידשתו", "הוו", "קידושי", "כתב", "רחמנא", "כי", "יקח", "ולא", "כי", "תקח:"]

def words : List String := paragraph8 ++ paragraph9
abbrev doubts131 (exitVerse takingVerse : Bool) := (!exitVerse, !takingVerse)

theorem textualCase  :
    ((words.drop 9).take 5 = ["דאי", "כתב", "רחמנא", "כי", "יקח"] ∧
     (words.drop 16).take 6 = ["קידושין", "דיהב", "לה", "בעל", "דידה", "הוו"]) ∧
    (doubts131 false true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e t : Bool) :
    ((words.drop 26).take 5 = ["ואי", "כתב", "רחמנא", "ויצאה", "חנם"] ∧
     (words.drop 43).take 5 = ["כי", "יקח", "ולא", "כי", "תקח:"]) ∧
    (doubts131 e t = (false,false) ↔ e = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> decide

end Talmud.TwoNecessaryVersesForBetrothalMoney
