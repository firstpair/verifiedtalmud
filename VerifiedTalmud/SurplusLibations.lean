import VerifiedTalmud.Catalog
/-! 90a:17–18. The flag says whether it is surplus. The Gemara asks what they are. -/
namespace Talmud.SurplusLibations
open Catalog

def paragraph17 : List String := ["תנן", "התם", "מותר", "נסכים", "לקיץ", "המזבח"]
def paragraph18 : List String := ["מאי", "מותר", "נסכים"]

def words : List String := paragraph17 ++ paragraph18
abbrev use2637 (surplus : Bool) : String := if surplus then "altar offerings" else "libation"

theorem textualCase  :
    ((words.drop 0).take 6 = ["תנן", "התם", "מותר", "נסכים", "לקיץ", "המזבח"]) ∧
    (use2637 true = "altar offerings") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["מאי", "מותר", "נסכים"]) ∧
    (use2637 false = "libation") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SurplusLibations
