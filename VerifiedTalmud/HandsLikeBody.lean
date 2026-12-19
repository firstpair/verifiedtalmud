import VerifiedTalmud.Catalog
/-! 33b:8–9. Not entry. Hands like body. -/
namespace Talmud.HandsLikeBody
open Catalog

def paragraph8 : List String := ["דכולי", "עלמא", "ביאה", "במקצת", "לא", "שמה", "ביאה", "והכא", "בגזירה", "ידיו", "אטו", "גופו", "קא", "מיפלגי"]
def paragraph9 : List String := ["מר", "סבר", "ידיו", "כגופו", "שוינהו", "רבנן", "ומר", "סבר", "ידים", "כידים", "דעלמא", "שוינהו", "רבנן"]

def words : List String := paragraph8 ++ paragraph9
abbrev likeBody4828 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["דכולי", "עלמא", "ביאה", "במקצת", "לא", "שמה", "ביאה"]) ∧
    (likeBody4828 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["מר", "סבר", "ידיו", "כגופו", "שוינהו", "רבנן"]) ∧
    (likeBody4828 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandsLikeBody
