import VerifiedTalmud.Catalog
/-! 6b:6. The flag says whether it is the thanks offering’s. Of the thanks loaves. -/
namespace Talmud.ThanksOfferingLoaves
open Catalog

def words : List String := ["קתני", "מיהת", "ככרות", "של", "תרומה", "מאי", "תרומה", "תרומת", "לחמי", "תודה", "תרומת", "לחמי", "תודה", "באפיה", "מאי", "בעיא"]

abbrev teruma2970 (thanks : Bool) : Bool := thanks

theorem textualCase  :
    ((words.drop 0).take 5 = ["קתני", "מיהת", "ככרות", "של", "תרומה"]) ∧
    (teruma2970 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["תרומת", "לחמי", "תודה"]) ∧
    (teruma2970 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThanksOfferingLoaves
