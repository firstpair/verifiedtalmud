import VerifiedTalmud.Catalog
/-! 59b:3–4. Fix formal enactment without a later release and vary whether the reason remains. Only formal enactments are tested. Treat the new vote as an express decision permitting return. The reply gives this independent function to the Sinai verse. -/
namespace Talmud.ReturnToYourTentsAndANewVote
open Catalog

def paragraph3 : List String := ["והרי", "פריה", "ורביה", "שנאמרה", "לבני", "נח", "דכתיב", "(בראשית", "ט,", "ז)", "ואתם", "פרו", "ורבו", "ונשנית", "בסיני", "(דברים", "ה,", "כו)", "לך", "אמור", "להם", "שובו", "לכם", "לאהליכם", "לישראל", "נאמרה", "ולא", "לבני", "נח"]
def paragraph4 : List String := ["ההוא", "לכל", "דבר", "שבמנין", "צריך", "מנין", "אחר", "להתירו", "הוא", "דאתא"]

def words : List String := paragraph3 ++ paragraph4
abbrev stillBound (formal _reasonGone newVote : Bool) := formal && !newVote

theorem textualCase (g : Bool) :
    ((words.drop 21).take 3 = ["שובו", "לכם", "לאהליכם"] ∧
     (words.drop 30).take 7 = ["לכל", "דבר", "שבמנין", "צריך", "מנין", "אחר", "להתירו"]) ∧
    (stillBound true g false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (v : Bool) :
    ((words.drop 30).take 9 = ["לכל", "דבר", "שבמנין", "צריך", "מנין", "אחר", "להתירו", "הוא", "דאתא"]) ∧
    (stillBound true true v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ReturnToYourTentsAndANewVote
