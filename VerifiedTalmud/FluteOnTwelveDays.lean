import VerifiedTalmud.Catalog
/-! 10a:11–12. Twelve days. Full Hallel. -/
namespace Talmud.FluteOnTwelveDays
open Catalog

def paragraph11 : List String := ["ואימא", "הכי", "נמי", "אם", "כן", "מאי", "ולא", "כלום:"]
def paragraph12 : List String := ["שנים", "עשר", "יום", "בשנה", "מכה", "בחליל", "וכו':", "מאי", "שנא", "הני", "הואיל", "ויחיד", "גומר", "בהן", "את", "ההלל"]

def words : List String := paragraph11 ++ paragraph12
abbrev days5064 : Nat := 12

theorem textualCase  :
    ((words.drop 8).take 6 = ["שנים", "עשר", "יום", "בשנה", "מכה", "בחליל"]) ∧
    (days5064 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["הואיל", "ויחיד", "גומר", "בהן", "את", "ההלל"]) ∧
    (days5064 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FluteOnTwelveDays
