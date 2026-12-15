import VerifiedTalmud.Catalog
/-! 71b:3–4. The wife forbids herself the benefit if she adorns herself. While unannulled, that restriction depends on the condition. The text names Rav Kahana without resolving his catalog namesakes. The self-directed restriction can be annulled. The reverse wording does not impose the same restriction under the stated marital obligation. -/
namespace Talmud.AdornmentAndTheDirectionOfTheVow
open Catalog

def paragraph3 : List String := ["אלא", "הכא", "במאי", "עסקינן", "כגון", "דתלינהו", "לקישוטיה", "בתשמיש", "המטה", "דאמרה", "יאסר", "הנאת", "תשמישך", "עלי", "אם", "אתקשט", "כדאמר", "רב", "כהנא"]
def paragraph4 : List String := ["דאמר", "רב", "כהנא", "הנאת", "תשמישי", "עליך", "כופה", "ומשמשתו", "הנאת", "תשמישך", "עלי", "יפר", "לפי", "שאין", "מאכילין", "לאדם", "דבר", "האסור", "לו"]

def words : List String := paragraph3 ++ paragraph4
abbrev operative (selfDirected adorned annulled : Bool) := selfDirected && adorned && !annulled

theorem textualCase (a : Bool) :
    ((words.drop 10).take 6 = ["יאסר", "הנאת", "תשמישך", "עלי", "אם", "אתקשט"]) ∧
    (operative true a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a n : Bool) :
    ((words.drop 27).take 4 = ["הנאת", "תשמישך", "עלי", "יפר"]) ∧
    (operative true a true = false ∧ operative false a n = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> decide

end Talmud.AdornmentAndTheDirectionOfTheVow
