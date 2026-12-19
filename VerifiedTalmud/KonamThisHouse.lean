import VerifiedTalmud.Catalog
/-! 42b:4. The flag says whether this house. Forbidden. -/
namespace Talmud.KonamThisHouse
open Catalog

def words : List String := ["ומי", "איכא", "למ\"ד", "ל\"ש", "נכסים", "אלו", "ול\"ש", "נכסי", "והא", "תנן", "האומר", "לחבירו", "קונם", "לתוך", "ביתך", "שאני", "נכנס", "שדך", "שאני", "לוקח", "מת", "או", "שמכרו", "לאחר", "מותר", "לבית", "זה", "שאני", "נכנס", "שדה", "זו", "שאני", "לוקח", "מת", "או", "שמכרו", "לאחר", "אסור"]

abbrev forbidden5052 (this : Bool) : Bool := this

theorem textualCase  :
    ((words.drop 20).take 5 = ["מת", "או", "שמכרו", "לאחר", "מותר"]) ∧
    (forbidden5052 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 13 = ["לבית", "זה", "שאני", "נכנס", "שדה", "זו", "שאני", "לוקח", "מת", "או", "שמכרו", "לאחר", "אסור"]) ∧
    (forbidden5052 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KonamThisHouse
