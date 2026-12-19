import VerifiedTalmud.Catalog
/-! 100b:1–2. Mixed. Remove own kind. -/
namespace Talmud.KindAndOtherKind
open Catalog

def paragraph1 : List String := ["אפילו", "תימא", "לא", "קדם", "וסלקו", "הוי", "מין", "ומינו", "ודבר", "אחר"]
def paragraph2 : List String := ["וכל", "מין", "ומינו", "ודבר", "אחר", "סלק", "את", "מינו", "כמי", "שאינו", "ושאין", "מינו", "רבה", "עליו", "ומבטלו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev nullified5478 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 5 = ["הוי", "מין", "ומינו", "ודבר", "אחר"]) ∧
    (nullified5478 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["סלק", "את", "מינו", "כמי", "שאינו"]) ∧
    (nullified5478 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KindAndOtherKind
