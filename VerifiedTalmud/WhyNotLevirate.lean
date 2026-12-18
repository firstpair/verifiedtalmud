import VerifiedTalmud.Catalog
/-! 5b:7. The flag says whether she was warned and secluded. The Gemara asks. -/
namespace Talmud.WhyNotLevirate
open Catalog

def words : List String := ["ואם", "מת", "חולצת", "אמאי", "תתייבם", "נמי", "יבומי"]

abbrev levirate2930 (warnedSecluded : Bool) : Bool := !warnedSecluded

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואם", "מת", "חולצת"]) ∧
    (levirate2930 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["אמאי", "תתייבם", "נמי", "יבומי"]) ∧
    (levirate2930 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyNotLevirate
