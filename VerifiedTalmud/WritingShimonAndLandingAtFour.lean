import VerifiedTalmud.Catalog
/-! 97b:12. Represent the first two letters by their letter identities, using medial mem inside the longer word. They occur as the initial segment of the completed name. A single uninterrupted throw ending at eight passes four without landing there. This defeats the analogy while leaving the liability question open. -/
namespace Talmud.WritingShimonAndLandingAtFour
open Catalog

def words : List String := ["ודקאמרת", "הרי", "כתב", "שם", "משמעון", "מי", "דמי", "התם", "כמה", "דלא", "כתיב", "שם", "לא", "מכתיב", "ליה", "שמעון", "הכא", "כמה", "דלא", "זריק", "ארבע", "לא", "מיזדרקי", "ליה", "תמני:"]

abbrev name251 := ["ש","מ","ע","ו","ן"]
abbrev lands251 (distance stop : Nat) := distance = stop

theorem textualCase  :
    ((words.drop 1).take 4 = ["הרי", "כתב", "שם", "משמעון"] ∧
     (words.drop 8).take 8 = ["כמה", "דלא", "כתיב", "שם", "לא", "מכתיב", "ליה", "שמעון"]) ∧
    (name251.take 2 = ["ש","מ"] ∧ name251.take 2 ++ name251.drop 2 = name251) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 9 = ["הכא", "כמה", "דלא", "זריק", "ארבע", "לא", "מיזדרקי", "ליה", "תמני:"]) ∧
    (lands251 8 8 ∧ ¬ lands251 8 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WritingShimonAndLandingAtFour
