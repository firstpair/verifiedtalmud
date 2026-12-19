import VerifiedTalmud.Catalog
/-! 49b:1–2. For itself. Stays. -/
namespace Talmud.OnceReturnedReturned
open Catalog

def paragraph1 : List String := ["אבל", "כללו", "גמר", "מיניה", "(לצפון)", "שפיר", "אלא", "אי", "סבירא", "לן", "דלא", "הוא", "גמר", "מכללו", "ולא", "כללו", "גמר", "מיניה", "האי", "לגופיה", "איצטריך"]
def paragraph2 : List String := ["כיון", "דאהדריה", "אהדריה"]

def words : List String := paragraph1 ++ paragraph2
abbrev returned5571 : Bool := true

theorem textualCase  :
    ((words.drop 18).take 3 = ["האי", "לגופיה", "איצטריך"]) ∧
    (returned5571 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["כיון", "דאהדריה", "אהדריה"]) ∧
    (returned5571 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnceReturnedReturned
