import VerifiedTalmud.Catalog
/-! 145b:6–7. The flag says whether the request matches the original. Only as was done. -/
namespace Talmud.GroomsmanReciprocity
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "עשה", "עמו", "בפומבי", "ובקש", "לעשות", "עמו", "בצנעא", "יכול", "לומר", "לו", "בפומבי", "אעשה", "עמך", "כדרך", "שעשית", "עמי", "עשה", "עמו", "בבתולה", "ובקש", "לעשות", "עמו", "באלמנה", "יכול", "לומר", "לו", "בבתולה", "אעשה", "עמך", "כדרך", "שעשית", "עמי"]
def paragraph7 : List String := ["עשה", "עמו", "בשניה", "ובקש", "לעשות", "עמו", "בראשונה", "יכול", "לומר", "לו", "לכשתשא", "אשה", "אחרת", "אעשה", "עמך", "עשה", "עמו", "באחת", "ובקש", "לעשות", "עמו", "בשתים", "יכול", "לומר", "לו", "באחת", "אעשה", "עמך", "כדרך", "שעשית", "עמי"]

def words : List String := paragraph6 ++ paragraph7
abbrev mustReciprocate3273 (same : Bool) : Bool := same

theorem textualCase  :
    ((words.drop 2).take 7 = ["עשה", "עמו", "בפומבי", "ובקש", "לעשות", "עמו", "בצנעא"]) ∧
    (mustReciprocate3273 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 59).take 6 = ["באחת", "אעשה", "עמך", "כדרך", "שעשית", "עמי"]) ∧
    (mustReciprocate3273 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GroomsmanReciprocity
