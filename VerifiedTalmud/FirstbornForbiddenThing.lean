import VerifiedTalmud.Catalog
/-! 13a:1–5. Dispute. Forbidden thing. -/
namespace Talmud.FirstbornForbiddenThing
open Catalog

def paragraph1 : List String := ["דמחית", "בשר", "בכור", "קמיה", "ומחית", "בשר", "דהאיך", "גביה", "ואמר", "זה", "כזה", "ותנאי", "היא"]
def paragraph2 : List String := ["לא", "דכולי", "עלמא", "לפני", "זריקת", "דמים", "ומאי", "טעמא", "דמאן", "דשרי", "אמר", "קרא", "כי", "ידור", "עד", "שידור", "בדבר", "הנדור", "לאפוקי", "בכור", "דדבר", "האסור", "הוא"]
def paragraph3 : List String := ["ומאן", "דאסר", "אמר", "קרא", "לה'", "לרבות", "דבר", "האסור"]
def paragraph4 : List String := ["ומאן", "שרי", "לה'", "מאי", "עביד", "ליה", "מיבעי", "ליה", "למתפיס", "בחטאת", "ואשם"]
def paragraph5 : List String := ["ומה", "ראית", "לרבות", "חטאת", "ואשם", "ולהוציא", "את", "הבכור", "מרבה", "אני", "חטאת", "ואשם", "שהוא", "מתפיס", "בנדר", "ומוציא", "אני", "את", "הבכור", "שהוא", "קדוש", "ממעי", "אמו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev vow5517 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 5 = ["ואמר", "זה", "כזה", "ותנאי", "היא"]) ∧
    (vow5517 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 5 = ["לאפוקי", "בכור", "דדבר", "האסור", "הוא"]) ∧
    (vow5517 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornForbiddenThing
